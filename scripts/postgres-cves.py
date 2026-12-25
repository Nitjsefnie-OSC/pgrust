#!/usr/bin/env python3
"""File an issue for every PostgreSQL security fix this port does not have on record yet.

Reads PostgreSQL's advisory table and keeps the holes of the major version named in postgres-reference.lock that were
fixed after the minor version named there. Those that no issue labelled `postgres-cve`, open or closed, names yet go into
one new issue for each release that fixes them. .github/workflows/postgres-cves.yml runs it every three hours.

--dry-run   print the issues instead of filing them.
"""
import html
import json
import re
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

URL = "https://www.postgresql.org/support/security/"
LABEL = "postgres-cve"


def rows(page):
    """The table's rows: (CVE, versions with the fix, component and score, description).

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
        out.append((cells[0][0], " ".join(cells[2]).split(", "), component, " ".join(cells[4]).removesuffix(" more details")))
    return out


def missing(table, base, known):
    """The rows fixed after `base` in its major version and not in `known`, by the version that fixes them.

    >>> table = [("CVE-1-1", ["18.7", "17.12"], "", ""), ("CVE-1-2", ["18.10"], "", ""), ("CVE-1-3", ["18.6"], "", "")]
    >>> table += [("CVE-1-4", ["17.12"], "", ""), ("CVE-1-5", ["18.7"], "", "")]
    >>> {v: [r[0] for r in found] for v, found in missing(table, "18.6", {"CVE-1-5"}).items()}
    {'18.7': ['CVE-1-1'], '18.10': ['CVE-1-2']}
    """
    major, minor = base.split(".")
    out = {}
    for row in table:
        for version in row[1]:
            have = re.fullmatch(rf"{major}\.(\d+)", version)
            if have and int(have[1]) > int(minor) and row[0] not in known:
                out.setdefault(version, []).append(row)
    return out


def issue(version, found, base):
    def text(s):
        return html.escape(s, quote=False).replace("@", "&#64;")

    many = len(found) != 1
    title = f"PostgreSQL {version} fixes {len(found)} security {'holes' if many else 'hole'} this port of {base} may share"
    items = "\n".join(f"- [ ] [{cve}]({URL}{cve}/) ({text(part)}): {text(what)}" for cve, _, part, what in found)
    body = f"""## Description

This server is a port of PostgreSQL {base}. PostgreSQL {version} fixes {'these holes' if many else 'this hole'}, and no issue here names {'them' if many else 'it'} yet:

{items}

## Expected Behavior

Each one is tried on this server and then ticked: fixed here, or shown not to apply (a tool or a language this port does not ship, or a fault Rust rules out).

## Environment / Context

`postgres-reference.lock` names {base}. Release notes: https://www.postgresql.org/docs/release/{version}/

## Discovered During

The scheduled check `.github/workflows/postgres-cves.yml` of {URL}
"""
    return title, body


def fetch(url):
    for wait in (10, 60, None):
        try:
            with urllib.request.urlopen(url, timeout=60) as r:
                return r.read().decode()
        except OSError:
            if wait is None:
                raise
            time.sleep(wait)


def gh(*args):
    return subprocess.run(["gh", *args], check=True, stdout=subprocess.PIPE, text=True).stdout


def main():
    lock = (Path(__file__).parent.parent / "postgres-reference.lock").read_text()
    base = re.search(r"^version=(\d+\.\d+)$", lock, re.M)[1]
    table = rows(fetch(URL))
    if not any(v.startswith(base.split(".")[0] + ".") for r in table for v in r[1]):
        sys.exit(f"{URL}: no row for PostgreSQL {base.split('.')[0]} found; has the page changed?")
    filed = json.loads(gh("issue", "list", "--label", LABEL, "--state", "all", "--limit", "1000", "--json", "title,body"))
    known = set(re.findall(r"CVE-\d+-\d+", json.dumps(filed)))
    new = missing(table, base, known)
    for version, found in new.items():
        title, body = issue(version, found, base)
        if "--dry-run" in sys.argv:
            print(title, body, sep="\n\n")
        else:
            print(gh("issue", "create", "--title", title, "--label", f"{LABEL},bug", "--body", body).strip())
    print(f"{len(table)} advisories read, {len(known)} on record, {sum(map(len, new.values()))} new")


if __name__ == "__main__":
    main()
