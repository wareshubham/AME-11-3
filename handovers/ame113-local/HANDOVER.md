# Local Codex handover — unrestricted AME(11,3)

Resume the exact decision run that exhausted memory. Decide whether one normalized pure state of eleven qutrits can have every five-qutrit marginal equal to the identity divided by 243. The user wants a final proof or counterexample. Keep the 177,147 complex amplitudes unrestricted. There is currently no verified verdict.

## Start here

Extract the whole ZIP into one folder on the 64 GB machine and open that folder in Codex. Give the local agent this instruction:

> Read HANDOVER.md, run the controls, then execute and monitor the unrestricted run through completion. Independently verify any candidate model or refutation. Report the verdict, exact evidence path, peak memory and termination reason. If the run is inconclusive, say so.

Use a 64-bit Linux shell. On Windows use WSL2, and on macOS use a Linux VM. Check how much memory the guest actually sees with `free -h`. The run needs Python 3.8+, a discoverable Z3 shared library, Bash, coreutils and util-linux. On Debian or Ubuntu the relevant packages are `python3 libz3-4 coreutils util-linux`. The Python solver uses ctypes and needs no pip packages. No Git checkout or remote branch is required.

From the extracted directory:

```bash
bash run-local.sh --check
bash run-local.sh
```

The check runs a pinned Bell pair and a pinned product state through the same direct SMT tactic. Expect `sat` for the first and `unsat` for the second. The full command reruns both controls, then launches one unrestricted job. Use a persistent terminal if disconnecting. The script prints its run directory immediately. Resources and exit code are written at completion.

## Where the previous run stopped

The bundled solver comes from research commit `66edddb` in AME-11-3. Both previous runs returned exactly `(:reason-unknown "out of memory")` and `unknown`. The 2 GiB run used default Z3 preprocessing with a 60-second solver timeout. The 8 GiB retry used the direct SMT tactic with a 120-second solver timeout. Those were process address-space ceilings. The historical raw outputs and command manifest are included. The out-of-memory failure occurred during the satisfiability check, before any model or proof was returned. The separate four-copy test returned feasible rational moments and supplied no tensor to resume. Start a fresh solver process.

The new defaults allow one hour of solver time and 65 minutes of wall time, plus 30 seconds of termination grace. The process address-space ceiling is at most 48 GiB and is reduced when the available memory or a visible cgroup v2 limit requires it, leaving 12 GiB of headroom at launch. A 64 GB machine does not guarantee a conclusive answer. If using a container with a hidden or cgroup v1 limit, confirm the container budget separately before launching. Avoid concurrent memory-heavy jobs.

## Acceptance and artifacts

Each run creates a fresh directory under `runs/` with a manifest, solver log, resource report and exit code. Z3 writes `evidence.smt2` only upon returning a model or proof. The process can exit zero after `unknown`, so read the log. Peak resident memory is the “peak_rss_kib” field in `resources.txt`.

- **sat** — Extract the real and imaginary amplitude functions on all valid ternary words. Site 0 occupies the least significant two bits, with digits 0, 1 and 2. Check the norm exactly. Independently form the 243-by-729 flattening for each of the 462 five-site cuts and verify its Gram matrix is exactly the identity divided by 243. Preserve algebraic numbers exactly. A decimal approximation cannot certify existence.
- **unsat** — Preserve the entire proof, solver version and input. Independently check the refutation and its correspondence with the unrestricted equations before claiming nonexistence. To inspect the generated assertions, run `python3 -B -c 'from unrestricted_amplitudes import problem; print(problem(11,3))' > assertions.smt2`. The runner separately sets the solver timeout and calls `(check-sat-using smt)` with proof production enabled.
- **unknown, timeout, or killed** — Preserve the log and resource report. Record Z3’s reason if available. Exit code 124 typically means the outer timeout fired. Code 137 indicates SIGKILL and needs OS or cgroup evidence to attribute it to memory exhaustion. Report that unrestricted existence remains unresolved.
