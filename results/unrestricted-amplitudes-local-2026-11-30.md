# Local solver return for unrestricted AME(11,3)

The local run finished with Z3's `unknown` verdict and the reason `out of memory`. It returned no model or refutation. Unrestricted AME(11,3) existence remains unresolved. [Raw solver log](../experiments/unrestricted-amplitudes-local-2026-11-30/solver.log)

| Field | Recorded value |
| --- | --- |
| Run ID | `20261130T174942Z-G08e9B` |
| Launch | 30 November 2026, 17:49:42 UTC |
| Solver | Z3 4.13.3.0, direct `smt` tactic with proof production enabled |
| Platform | Ubuntu 26.04 on WSL2, x86_64, Python 3.14.4 |
| Guest physical memory | 33,587,654,656 bytes (31.28 GiB) |
| Process address-space limit | 19,488,968,704 bytes (18.15 GiB) |
| Peak resident memory | 15,779,380 KiB (15.05 GiB) |
| Measured wall time | 376.441 seconds |
| Process exit code | `0` |
| Solver evidence file | `evidence.smt2` was absent |

The runner applied the handover's default memory rule against the WSL2 guest, which exposed about 31 GiB on the roughly 64 GiB Windows host. The memory limit exceeded the earlier 2 GiB and 8 GiB attempts. Z3 reported memory exhaustion before the solver and outer wall timeouts. The process exited normally after printing `unknown`. [Run manifest](../experiments/unrestricted-amplitudes-local-2026-11-30/manifest.txt) · [Resource report](../experiments/unrestricted-amplitudes-local-2026-11-30/resources.txt) · [Exit code](../experiments/unrestricted-amplitudes-local-2026-11-30/exit-code.txt)

## Checks

- The bundled preflight and the launch each reproduced `sat` for the pinned Bell pair and `unsat` for the pinned product state.
- The emitted formula included each of the 462 five-site masks exactly once. The cut assertion restricts each packed site digit to 0, 1 or 2 and zeros the erased digits in its arguments. The recursive subtotal definitions sum over the same erased digit on each side of the density-matrix entry. The resulting targets are a real diagonal of `1/243`, a zero real off-diagonal and a zero imaginary part. Tracing any cut imposes unit norm.
- The seven extracted files matched the bundled ZIP byte-for-byte. The SHA-256 of `problem(11, 3)` encoded as UTF-8 is `ea6f3f2729f94d41352e454e0452d5f8e50d3789e002379bbdf285e6f7893a60`. With the timeout line prepended and the direct SMT check appended as in `decide`, the exact string passed to Z3 has SHA-256 `a68362f0c737c703e66a92e5eeb3c479acd5b1c62addb7a0d3ccdee859c0f45c`.

The registration was published at `3b805c7af5c9365bdaac2ba32841f1f55e3196bc`. The executed files came from `977a09d22e2276d1dded5ffab00c91f063706e4b`. [Registration](../experiments/unrestricted-amplitudes-local-2026-11-30.manifest.json) · [Original handover](https://github.com/wareshubham/AME-11-3/blob/a44e2b9744ee46a586d9f2107985c520ec8a333a/handovers/ame113-local/HANDOVER.md)
