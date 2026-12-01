# syntax=docker/dockerfile:1
# jam-rs-target: jam-rs-verified's proved Rust block import (Gray Paper v0.8.1) as a JAM
# conformance-fuzzer target (jam-fuzzing fuzzer protocol v1). Standard target packaging
# (jam-fuzzing fuzz-proto/README.md): JAM_FUZZ, JAM_FUZZ_SPEC (tiny, fuzz or full),
# JAM_FUZZ_DATA_PATH, JAM_FUZZ_SOCK_PATH, optional JAM_FUZZ_LOG_LEVEL. The binary binds the socket
# itself and serves each connection as a fresh session; it runs as any uid.
# Build from the repository root: docker build -f crates/jam-rs-target/Dockerfile .
# (the context is filtered by crates/jam-rs-target/Dockerfile.dockerignore to Cargo.* and crates/).
# Rust as on the developers' machines (1.99.1, stable); CI's cargo test uses the runner's stable.
FROM rust:1.99.1-slim-bookworm AS build
WORKDIR /src
COPY Cargo.toml Cargo.lock ./
COPY crates crates
# Overflow checks on, as in the proof profile: the proofs model checked arithmetic, so an overflow
# the proofs rule out stops the session (a panic closes the connection) instead of wrapping.
ENV CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true
RUN cargo build --locked --release -p jam-rs-target \
    && cp target/release/jam-rs-target /usr/local/bin/jam-rs-target

FROM debian:bookworm-slim
COPY --from=build /usr/local/bin/jam-rs-target /usr/local/bin/jam-rs-target
ENTRYPOINT ["/usr/local/bin/jam-rs-target"]
