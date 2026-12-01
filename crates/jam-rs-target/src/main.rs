//! `jam-rs-target`: the fuzzer target executable.
//!
//! * With `JAM_FUZZ` set (the standard target packaging, jam-fuzzing `fuzz-proto/README.md`):
//!   requires `JAM_FUZZ_SPEC` (`tiny`, `fuzz` or `full`), `JAM_FUZZ_DATA_PATH` and
//!   `JAM_FUZZ_SOCK_PATH`, refuses to start if any is missing, binds the Unix socket and serves
//!   each connection as a fresh session, in its own thread, until the process is stopped.
//!   `JAM_FUZZ_LOG_LEVEL` (optional) sets the log level (stderr).
//! * `jam-rs-target stdio [SPEC]`: one session on stdin/stdout.
//! * `jam-rs-target session DIR… [--spec SPEC]`: replay recorded sessions in-process.

use std::os::unix::fs::PermissionsExt;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use jam_rs_target::params::of_spec;
use jam_rs_target::session::Level;
use jam_rs_target::{replay, serve, srs};

/// Each session runs on a thread with this stack. The proved code's input-driven recursions are
/// loops (docs/findings.md R1), so this is a margin, not a requirement.
const SESSION_STACK: usize = 256 << 20;

fn die(m: &str) -> ! {
    eprintln!("jam-rs-target: {m}");
    std::process::exit(1)
}

fn level() -> Level {
    Level::parse(&std::env::var("JAM_FUZZ_LOG_LEVEL").unwrap_or_default())
}

fn fuzz_mode() -> ! {
    let var = |v: &str| std::env::var(v).ok().filter(|s| !s.is_empty()).unwrap_or_else(|| die(&format!("JAM_FUZZ is set but {v} is missing")));
    let spec = var("JAM_FUZZ_SPEC");
    let data = PathBuf::from(var("JAM_FUZZ_DATA_PATH"));
    let sock = PathBuf::from(var("JAM_FUZZ_SOCK_PATH"));
    let params = Arc::new(of_spec(&spec).unwrap_or_else(|| die(&format!("unknown JAM_FUZZ_SPEC {spec:?} (tiny, fuzz or full)"))));
    let level = level();
    std::fs::create_dir_all(&data).unwrap_or_else(|e| die(&format!("{}: {e}", data.display())));
    if let Some(d) = sock.parent().filter(|d| !d.as_os_str().is_empty()) {
        std::fs::create_dir_all(d).unwrap_or_else(|e| die(&format!("{}: {e}", d.display())));
    }
    let _ = std::fs::remove_file(&sock);
    let srs = Arc::new(srs());
    let listener = UnixListener::bind(&sock).unwrap_or_else(|e| die(&format!("bind {}: {e}", sock.display())));
    // The fuzzer may run as another user than the container.
    let _ = std::fs::set_permissions(&sock, std::fs::Permissions::from_mode(0o666));
    eprintln!("jam-rs-target {}: GP 0.8.1, spec {spec}, listening on {}", env!("CARGO_PKG_VERSION"), sock.display());
    let mut id: u64 = 0;
    for conn in listener.incoming() {
        let mut stream = match conn {
            Ok(s) => s,
            Err(e) => {
                eprintln!("jam-rs-target: accept: {e}");
                continue;
            }
        };
        id += 1;
        let (params, srs) = (params.clone(), srs.clone());
        let sid = id;
        let spawned = std::thread::Builder::new()
            .name(format!("session-{sid}"))
            .stack_size(SESSION_STACK)
            .spawn(move || serve(&mut stream, &params, &srs, level, sid));
        if let Err(e) = spawned {
            eprintln!("jam-rs-target: session {sid}: {e}");
        }
    }
    die("listener closed")
}

fn stdio(spec: &str) {
    let params = of_spec(spec).unwrap_or_else(|| die(&format!("unknown spec {spec:?}")));
    let srs = srs();
    let mut io = Stdio { i: std::io::stdin().lock(), o: std::io::stdout().lock() };
    serve(&mut io, &params, &srs, level(), 0);
}

struct Stdio<I, O> {
    i: I,
    o: O,
}

impl<I: std::io::Read, O> std::io::Read for Stdio<I, O> {
    fn read(&mut self, b: &mut [u8]) -> std::io::Result<usize> {
        self.i.read(b)
    }
}

impl<I, O: std::io::Write> std::io::Write for Stdio<I, O> {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        self.o.write(b)
    }
    fn flush(&mut self) -> std::io::Result<()> {
        self.o.flush()
    }
}

fn sessions(args: &[String]) {
    let mut spec = "tiny".to_string();
    let mut dirs = Vec::new();
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--spec" && i + 1 < args.len() {
            spec = args[i + 1].clone();
            i += 2;
        } else {
            dirs.push(args[i].clone());
            i += 1;
        }
    }
    let params = of_spec(&spec).unwrap_or_else(|| die(&format!("unknown spec {spec:?}")));
    let srs = srs();
    let mut failed = false;
    for d in dirs {
        let t0 = std::time::Instant::now();
        let r = replay(Path::new(&d), &params, &srs, level()).unwrap_or_else(|e| die(&format!("{d}: {e}")));
        for m in &r.mismatches {
            println!("  {m}");
        }
        println!("{d}: {}/{} as recorded ({:.1?})", r.as_recorded, r.requests, t0.elapsed());
        failed |= r.as_recorded != r.requests;
    }
    if failed {
        std::process::exit(1);
    }
}

fn main() {
    if std::env::var_os("JAM_FUZZ").is_some() {
        fuzz_mode();
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(|s| s.as_str()) {
        Some("stdio") => stdio(args.get(1).map(|s| s.as_str()).unwrap_or("tiny")),
        Some("session") => sessions(&args[1..]),
        _ => {
            eprintln!("usage: JAM_FUZZ=1 JAM_FUZZ_SPEC=… JAM_FUZZ_DATA_PATH=… JAM_FUZZ_SOCK_PATH=… jam-rs-target");
            eprintln!("       jam-rs-target stdio [tiny|fuzz|full]");
            eprintln!("       jam-rs-target session DIR… [--spec tiny|fuzz|full]");
            std::process::exit(2);
        }
    }
}
