//! pg_isready: asks a server whether it accepts connections, as PostgreSQL's does (PQping): one startup packet, no
//! authentication, no TLS. Exit 0 accepting, 1 rejecting (57P03: starting up, shutting down, in recovery), 2 no
//! response, 3 no attempt (bad arguments).

use std::io::{Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::os::unix::net::UnixStream;
use std::time::Duration;

#[derive(Debug, PartialEq)]
enum Status {
    Accepting,
    Rejecting,
    NoResponse,
}

/// A connection to the server: a socket directory (a host that starts with `/`) or a TCP host.
fn connect(host: &str, port: u16, timeout: Option<Duration>) -> std::io::Result<Box<dyn Stream>> {
    if host.starts_with('/') {
        let s = UnixStream::connect(format!("{host}/.s.PGSQL.{port}"))?;
        s.set_read_timeout(timeout)?;
        s.set_write_timeout(timeout)?;
        return Ok(Box::new(s));
    }
    let mut last = std::io::Error::new(std::io::ErrorKind::NotFound, "no address");
    for addr in (host, port).to_socket_addrs()? {
        let s = match timeout {
            Some(t) => TcpStream::connect_timeout(&addr, t),
            None => TcpStream::connect(addr),
        };
        match s {
            Ok(s) => {
                s.set_read_timeout(timeout)?;
                s.set_write_timeout(timeout)?;
                return Ok(Box::new(s));
            }
            Err(e) => last = e,
        }
    }
    Err(last)
}

trait Stream: Read + Write {}
impl<T: Read + Write> Stream for T {}

/// The server's answer to a startup packet for `user` and `dbname`: any authentication request, or an error other than
/// 57P03 (a wrong password, a missing database), means it accepts connections.
fn ping(host: &str, port: u16, user: &str, dbname: &str, timeout: Option<Duration>) -> Status {
    let answer = (|| -> std::io::Result<Status> {
        let mut s = connect(host, port, timeout)?;
        let mut body = 196608u32.to_be_bytes().to_vec(); // protocol 3.0
        for (k, v) in [("user", user), ("database", dbname)] {
            body.extend_from_slice(k.as_bytes());
            body.push(0);
            body.extend_from_slice(v.as_bytes());
            body.push(0);
        }
        body.push(0);
        let mut packet = (body.len() as u32 + 4).to_be_bytes().to_vec();
        packet.extend_from_slice(&body);
        s.write_all(&packet)?;
        let mut head = [0u8; 5];
        s.read_exact(&mut head)?;
        if head[0] != b'E' {
            return Ok(Status::Accepting);
        }
        let len = (u32::from_be_bytes([head[1], head[2], head[3], head[4]]) as usize).saturating_sub(4).min(65536);
        let mut fields = vec![0u8; len];
        s.read_exact(&mut fields)?;
        let sqlstate = fields.split(|b| *b == 0).find_map(|f| f.strip_prefix(b"C"));
        Ok(match sqlstate {
            Some(b"57P03") => Status::Rejecting,
            Some(_) => Status::Accepting,
            None => Status::NoResponse,
        })
    })();
    answer.unwrap_or(Status::NoResponse)
}

const HELP: &str = "pg_isready issues a connection check to a PostgreSQL database.

Usage:
  pg_isready [OPTION]...

Options:
  -d, --dbname=DBNAME      database name
  -q, --quiet              run quietly
  -V, --version            output version information, then exit
  -?, --help               show this help, then exit
  -h, --host=HOSTNAME      database server host or socket directory
  -p, --port=PORT          database server port
  -t, --timeout=SECS       seconds to wait when attempting connection, 0 disables (default: 3)
  -U, --username=USERNAME  user name to connect as
";

fn main() {
    let env = |k: &str| std::env::var(k).ok().filter(|v| !v.is_empty());
    let mut host = env("PGHOST").unwrap_or_else(|| "/tmp".to_string());
    let mut port = env("PGPORT").unwrap_or_else(|| "5432".to_string());
    let mut user = env("PGUSER").or_else(|| env("USER")).unwrap_or_else(|| "postgres".to_string());
    let mut dbname = env("PGDATABASE");
    let mut timeout = env("PGCONNECT_TIMEOUT").unwrap_or_else(|| "3".to_string());
    let mut quiet = false;
    let bad = |why: String| -> ! {
        eprintln!("pg_isready: error: {why}\npg_isready: hint: Try \"pg_isready --help\" for more information.");
        std::process::exit(3)
    };
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        // `-hHOST`, `-h HOST`, `--host=HOST` and `--host HOST` all name the option and its value
        let (name, inline) = match arg.strip_prefix("--") {
            Some(long) => match long.split_once('=') {
                Some((n, v)) => (format!("--{n}"), Some(v.to_string())),
                None => (arg.clone(), None),
            },
            None if arg.len() > 2 && arg.starts_with('-') => (arg[..2].to_string(), Some(arg[2..].to_string())),
            None => (arg.clone(), None),
        };
        let target = match name.as_str() {
            "-q" | "--quiet" => {
                quiet = true;
                continue;
            }
            "-V" | "--version" => {
                println!("pg_isready (pgrust) {}", env!("CARGO_PKG_VERSION"));
                return;
            }
            "-?" | "--help" => {
                print!("{HELP}");
                return;
            }
            "-h" | "--host" => &mut host,
            "-p" | "--port" => &mut port,
            "-t" | "--timeout" => &mut timeout,
            "-U" | "--username" => &mut user,
            "-d" | "--dbname" => dbname.insert(String::new()),
            _ => bad(format!("unrecognized option \"{arg}\"")),
        };
        *target = inline.or_else(|| args.next()).unwrap_or_else(|| bad(format!("option \"{name}\" requires an argument")));
    }
    let port_no: u16 = port.parse().unwrap_or_else(|_| bad(format!("invalid port number: \"{port}\"")));
    let secs: u64 = timeout.parse().unwrap_or_else(|_| bad(format!("invalid timeout: \"{timeout}\"")));
    let dbname = dbname.unwrap_or_else(|| user.clone());
    let status = ping(&host, port_no, &user, &dbname, (secs > 0).then(|| Duration::from_secs(secs)));
    let (text, code) = match status {
        Status::Accepting => ("accepting connections", 0),
        Status::Rejecting => ("rejecting connections", 1),
        Status::NoResponse => ("no response", 2),
    };
    if !quiet {
        println!("{host}:{port} - {text}");
    }
    std::process::exit(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;

    /// A server that answers one startup packet with `reply`.
    fn server(reply: &'static [u8]) -> u16 {
        let l = TcpListener::bind("127.0.0.1:0").unwrap();
        let port = l.local_addr().unwrap().port();
        std::thread::spawn(move || {
            let (mut s, _) = l.accept().unwrap();
            let mut len = [0u8; 4];
            s.read_exact(&mut len).unwrap();
            let mut rest = vec![0u8; u32::from_be_bytes(len) as usize - 4];
            s.read_exact(&mut rest).unwrap();
            assert!(rest.windows(11).any(|w| w == b"user\0alice\0"));
            s.write_all(reply).unwrap();
        });
        port
    }

    fn error(sqlstate: &str) -> &'static [u8] {
        let fields = format!("SFATAL\0C{sqlstate}\0Mno\0\0");
        let mut m = vec![b'E'];
        m.extend_from_slice(&(fields.len() as u32 + 4).to_be_bytes());
        m.extend_from_slice(fields.as_bytes());
        m.leak()
    }

    #[test]
    fn the_answer_is_the_servers_first_message() {
        let t = Some(Duration::from_secs(5));
        // AuthenticationCleartextPassword: the server is up, whatever the password
        assert_eq!(ping("127.0.0.1", server(b"R\0\0\0\x08\0\0\0\x03"), "alice", "db", t), Status::Accepting);
        assert_eq!(ping("127.0.0.1", server(error("57P03")), "alice", "db", t), Status::Rejecting);
        assert_eq!(ping("127.0.0.1", server(error("3D000")), "alice", "db", t), Status::Accepting);
        // a server that closes without a word, and a port nobody listens on
        assert_eq!(ping("127.0.0.1", server(b""), "alice", "db", t), Status::NoResponse);
        let closed = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
        assert_eq!(ping("127.0.0.1", closed, "alice", "db", t), Status::NoResponse);
    }
}
