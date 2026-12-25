#!/usr/bin/env python3
"""File an issue for every published security hole this server may have and that is not on record yet.

- PostgreSQL: its advisory table, the holes of the major version this server reports that were fixed after the minor
  version it reports (PG_COMPAT_VERSION, raised once every fix of a release is in) or have no fix yet; one issue for each
  release that fixes them.
- The libraries built in: OpenSSL's list for the version in Cargo.lock, and the advisories of osv.dev for every other crate
  in it (those marked informational left out); one issue for all of them.

On record is what an issue labelled `postgres-cve`, open or closed, names. .github/workflows/postgres-cves.yml runs it
every three hours.

--dry-run   print the issues instead of filing them.
"""
import html
import json
import re
import subprocess
import sys
import time
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

URL = "https://www.postgresql.org/support/security/"
OPENSSL = "https://openssl-library.org/news/vulnerabilities/"
OSV = "https://api.osv.dev/v1/"
LABEL = "postgres-cve"


def rows(page):
    """The table's rows: (CVE, versions with the fix or the affected major versions, component and score, description).

    >>> cell = "<tr><td><a>CVE-2026-1</a><br/><a>Announcement</a></td><td>18, 17</td><td>18.7, 17.12</td>"
    >>> cell += "<td>core server<br/><a>4.3</a><br/><span>AV:N/AC:L</span></td><td>PostgreSQL a &lt; b<br/><a>more details</a></td></tr>"
    >>> rows("<tr><th>Reference</th></tr>" + cell)
    [('CVE-2026-1', ['18.7', '17.12'], 'core server, 4.3', 'PostgreSQL a < b')]
    """
    out = []
    for row in re.findall(r"<tr>(.*?)</tr>", page, re.S):
        cells = [html.unescape(re.sub(r"<[^>]+>", " ", c)).split() for c in re.findall(r"<td>(.*?)</td>", row, re.S)]
        if len(cells) != 5 or not re.fullmatch(r"CVE-\d+-\d+", cells[0][0]):
            continue
        component = " ".join(w for w in cells[3] if not w.startswith("AV:"))
        component = re.sub(r" (\d+\.\d)$", r", \1", component)
        fixed = " ".join(cells[2]) if re.search(r"\d", " ".join(cells[2])) else " ".join(cells[1])
        out.append((cells[0][0], fixed.split(", "), component, " ".join(cells[4]).removesuffix(" more details")))
    return out


def missing(table, base, known):
    """The rows fixed after `base` in its major version or not at all, and not in `known`, by the version that fixes them.

    >>> table = [("CVE-1-1", ["18.7", "17.12"], "", ""), ("CVE-1-2", ["18.10"], "", ""), ("CVE-1-3", ["18.6"], "", "")]
    >>> table += [("CVE-1-4", ["17.12"], "", ""), ("CVE-1-5", ["18.7"], "", "")]
    >>> {v: [r[0] for r in found] for v, found in missing(table, "18.6", {"CVE-1-5"}).items()}
    {'18.7': ['CVE-1-1'], '18.10': ['CVE-1-2']}
    >>> missing([("CVE-1-6", ["19", "18"], "", ""), ("CVE-1-7", ["17"], "", "")], "18.6", set())
    {'': [('CVE-1-6', ['19', '18'], '', '')]}
    """
    major, minor = base.split(".")
    out = {}
    for row in table:
        for version in row[1]:
            have = re.fullmatch(rf"{major}\.(\d+)", version)
            if row[0] not in known and (version == major or have and int(have[1]) > int(minor)):
                out.setdefault(version if have else "", []).append(row)
    return out


def openssl(page, version):
    """OpenSSL's holes in `version`: (CVE, severity, title, the version that fixes it).

    >>> hole = "<h4>CVE-2026-1</h4><dt>Severity</dt> High <dt>Title</dt> A hole <dt>Found by</dt> X <dt>Affected</dt> "
    >>> openssl(hole + "from 4.0.0 before 4.0.3 from 3.6.0 before 3.6.5", "3.6.3")
    [('CVE-2026-1', 'High', 'A hole', '3.6.5')]
    >>> openssl(hole + "from 3.6.0 before 3.6.3", "3.6.3")
    []
    """
    line, patch = version.rsplit(".", 1)
    text = " ".join(html.unescape(re.sub(r"<[^>]+>", " ", page)).split())
    out = {}
    for part in re.split(r"(?=CVE-\d+-\d+ Severity )", text)[1:]:
        fixed = re.search(rf"from {re.escape(line)}\.\d+ before {re.escape(line)}\.(\d+)", part)
        head = re.match(r"(CVE-\d+-\d+) Severity (\w+) .*?Title (.*?) Found by", part)
        if head and fixed and int(fixed[1]) > int(patch):
            out[head[1]] = (head[1], head[2], head[3], f"{line}.{fixed[1]}")
    return list(out.values())


def crates(lock):
    """The advisories of every registry crate in Cargo.lock: (crate and version, [(names, title)])."""
    names = re.findall(r'name = "([^"]+)"\nversion = "([^"]+)"\nsource = "registry', lock)
    asked = {"queries": [{"package": {"ecosystem": "crates.io", "name": n}, "version": v} for n, v in names]}
    found = [[v["id"] for v in r.get("vulns", [])] for r in json.loads(fetch(OSV + "querybatch", asked))["results"]]
    with ThreadPoolExecutor(8) as pool:
        entries = dict(zip(sum(found, []), pool.map(lambda i: json.loads(fetch(OSV + "vulns/" + i)), sum(found, []))))
    for (name, version), ids in zip(names, found):
        holes = {}
        for v in map(entries.get, ids):
            if not any(a.get("database_specific", {}).get("informational") for a in v["affected"]):
                ids = sorted({v["id"], *v.get("aliases", [])})
                # one hole may have an entry in each of two databases
                holes.setdefault(next((i for i in ids if i.startswith("CVE-")), ids[0]), (ids, v.get("summary", "")))
        if holes:
            yield f"{name} {version}", list(holes.values())


def libraries(lock, known):
    """The lines of an issue on the built-in libraries, and the number of holes in them."""
    lines, count = [], 0
    version = re.search(r'name = "openssl-src"\nversion = "[^"+]+\+([\d.]+)', lock)[1]
    for cve, severity, title, fixed in openssl(fetch(OPENSSL), version):
        if cve not in known:
            lines.append(f"- [ ] OpenSSL {version}, {cve} ({severity}, fixed in {fixed}): {text(title)}")
            count += 1
    for crate, holes in crates(lock):
        new = [h for h in holes if not known.intersection(h[0])]
        if new:
            lines.append(f"- [ ] `{crate}`:")
            lines += [f"  - {', '.join(ids)}: {text(title)}" for ids, title in new]
            count += len(new)
    return lines, count


def text(s):
    return html.escape(s, quote=False).replace("@", "&#64;")


def issue(version, found, base):
    many = len(found) != 1
    if not version:
        title = f"{len(found)} published PostgreSQL {'holes have' if many else 'hole has'} no fixed release yet"
    else:
        title = f"PostgreSQL {version} fixes {len(found)} security {'holes' if many else 'hole'} this port of {base} may share"
    items = "\n".join(f"- [ ] [{cve}]({URL}{cve}/) ({text(part)}): {text(what)}" for cve, _, part, what in found)
    body = f"""## Description

This server is a port of PostgreSQL {base}. {f'PostgreSQL {version} fixes' if version else 'No release fixes'} {'these holes' if many else 'this hole'}, and no issue here names {'them' if many else 'it'} yet:

{items}

## Expected Behavior

Each one is tried on this server and then ticked: fixed here, or shown not to apply (a tool or a language this port does not ship, or a fault Rust rules out).

## Environment / Context

The server reports {base}. Release notes: https://www.postgresql.org/docs/release/{version + '/' if version else ''}

## Discovered During

The scheduled check `.github/workflows/postgres-cves.yml` of {URL}
"""
    return title, body


def fetch(url, data=None):
    asked = urllib.request.Request(url, data and json.dumps(data).encode(), {"Content-Type": "application/json"} if data else {})
    for wait in (10, 60, None):
        try:
            with urllib.request.urlopen(asked, timeout=60) as r:
                return r.read().decode()
        except OSError:
            if wait is None:
                raise
            time.sleep(wait)


def gh(*args):
    return subprocess.run(["gh", *args], check=True, stdout=subprocess.PIPE, text=True).stdout


def main():
    root = Path(__file__).parent.parent
    consts = (root / "crates/backend/utils/misc/guc_tables/src/consts.rs").read_text()
    base = re.search(r'PG_COMPAT_VERSION: &str = "(\d+\.\d+)"', consts)[1]
    table = rows(fetch(URL))
    if not any(v.startswith(base.split(".")[0] + ".") for r in table for v in r[1]):
        sys.exit(f"{URL}: no row for PostgreSQL {base.split('.')[0]} found; has the page changed?")
    filed = json.loads(gh("issue", "list", "--label", LABEL, "--state", "all", "--limit", "1000", "--json", "title,body"))
    known = set(re.findall(r"(?:CVE|RUSTSEC)-\d+-\d+|GHSA(?:-\w{4}){3}", json.dumps(filed)))
    new = [issue(version, found, base) for version, found in missing(table, base, known).items()]
    lines, count = libraries((root / "Cargo.lock").read_text(), known)
    if lines:
        new.append((f"The libraries built into this server have {count} published {'holes' if count != 1 else 'hole'} not on record", f"""## Description

`Cargo.lock` names versions with these holes, and no issue here names them yet:

{chr(10).join(lines)}

## Expected Behavior

Each line is ticked once the library is updated, or shown not to matter: only used in tests, or the faulty part never called.

## Discovered During

The scheduled check `.github/workflows/postgres-cves.yml` of {OPENSSL} and https://osv.dev/
"""))
    for title, body in new:
        if "--dry-run" in sys.argv:
            print(title, body, sep="\n\n")
        else:
            print(gh("issue", "create", "--title", title, "--label", f"{LABEL},bug", "--body", body).strip())
    print(f"{len(table)} advisories read, {len(known)} names on record, {len(new)} new issues")


if __name__ == "__main__":
    main()
