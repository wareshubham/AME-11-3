# Higher-memory local solver run for unrestricted AME(11,3)

Z3 returned `unknown` with reason `out of memory`. It returned neither a model nor a refutation. Unrestricted AME(11,3) existence remains unresolved. [Raw solver log](../experiments/unrestricted-amplitudes-high-memory-2026-11-30/solver.log)

| Field | Higher-memory retry | Previous local run |
| --- | --- | --- |
| Process address-space limit | 38,461,870,080 bytes (35.82 GiB) | 19,488,968,704 bytes (18.15 GiB) |
| Peak resident memory | 36,432,428 KiB (34.74 GiB) | 15,779,380 KiB (15.05 GiB) |
| Measured wall time | 1,836.491 seconds | 376.441 seconds |
| Exit code | `0` | `0` |
| Solver verdict | `unknown`, out of memory | `unknown`, out of memory |

The retry used run ID `20261130T180155Z-4yyyyF`. It launched at 18:01:55 UTC on 30 November 2026 in Ubuntu 26.04 on WSL2, with Z3 4.13.3.0 and the direct `smt` tactic. A temporary WSL2 VM memory setting of 50 GB gave the guest 52,623,499,264 bytes of physical memory (49.01 GiB). The unchanged runner selected the exact process limit above. The temporary configuration file was removed after the VM started. Z3 reported memory exhaustion before either timeout. The run exited normally and created no `evidence.smt2`. [Retry manifest](../experiments/unrestricted-amplitudes-high-memory-2026-11-30/manifest.txt) · [Resource report](../experiments/unrestricted-amplitudes-high-memory-2026-11-30/resources.txt) · [Exit code](../experiments/unrestricted-amplitudes-high-memory-2026-11-30/exit-code.txt) · [Previous run](unrestricted-amplitudes-local-2026-11-30.md)

The runner, solver source and measurement helper have the same hashes as in the previous local run. Both the preflight and launch reproduced `sat` for the pinned Bell pair and `unsat` for the pinned product state. The repository's nine exact and algebraic-verifier unit tests passed. The solver input imposes every one of the 462 five-site marginal identities with all 177,147 complex amplitudes unrestricted. [Registration](../experiments/unrestricted-amplitudes-high-memory-2026-11-30.manifest.json) · [Handover](https://github.com/wareshubham/AME-11-3/blob/a44e2b9744ee46a586d9f2107985c520ec8a333a/handovers/ame113-local/HANDOVER.md)
