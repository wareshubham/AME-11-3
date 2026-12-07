# Local assignment — four-copy contraction identities for AME(11,3)

**Completed and independently replayed.** All 165,690 ten-site background orbits were covered. The four-copy equations are consistent over the rationals with rank 49,400. Unrestricted AME(11,3) remains open. [Full result and independent replay](../../results/four-copy-contractions-completion-2026-11-30.md)

The earlier run for backgrounds with up to four distinct permutations returned `consistent_in_tested_system` with 2,042 distinct backgrounds and rank 201. [Local result and verification](../../results/four-copy-contractions-local-2026-11-30.md)

The first all-background attempt reached its wall limit after logging 160,009 of 165,690 distinct orbits. [Full-scope attempt](../../results/four-copy-contractions-full-2026-11-30.md)

The previous amplitude search returned `unknown` from memory exhaustion. This job seeks a short rational contradiction valid for every eleven-qutrit pure state. It uses standard-library Python. Its 12 GiB cap fits below the previous WSL address-space budget. For a new run, check main for a newer claim or return, then record the commit, host budget and run directory before starting.

## Mathematical basis

Take four ket copies and four bra copies of a hypothetical AME tensor. At site j, connect the four kets to the four bras according to a permutation in S4. Use the real part of the resulting scalar, averaged over all permutations of the eleven sites. The resulting unknowns are linear averages of statistics of arbitrary tensors. Site symmetry of the tensor is never assumed.

1. Hold ten site permutations fixed. The signed sum over all 24 permutations on the last site vanishes: it inserts the four-index antisymmetrizer on a three-dimensional space. This is an exact identity for every tensor.
2. Whenever a ket and bra are connected at m ≥ 6 sites, contracting those indices leaves the reduced density matrix on 11−m sites. AME makes it the identity divided by 3^(11−m). Remove the pair, connect the remaining free indices by identity wires, and keep that rational factor. The same rule applies at any subsequent copy count. The empty diagram evaluates to one.
3. Renumbering kets and bras independently leaves the scalar invariant. Reversing all wires conjugates the scalar and preserves its real part. Sorting local permutations uses the site average in the definition above.
4. Combine the resulting rational linear equations. A nonzero constant as the only remaining term gives a candidate unrestricted nonexistence proof. An unresolved diagram is a variable; no value is assigned to it. Limiting the number of different permutations in the ten-site background limits the equations searched and imposes no condition on the state.

## Run and return

From this directory in a Linux checkout with Python 3.8+, GNU timeout and util-linux:

```bash
bash run-local.sh
```

The runner makes a fresh result directory, registers the exact input revision, hashes and budgets, checks known existing AME tensors and reproduces the four-qubit obstruction, then searches the eleven-qutrit identities. The local budget is one process, two hours and at most 12 GiB of address space. It does not require a larger WSL allocation. The run directory contains progress, resource usage, exit code, and the result JSON if the search completed. A timeout preserves its last reported progress; this version starts from scratch if rerun.

For `candidate_contradiction`, replay the emitted signed backgrounds and reconstruct the sum using an independent implementation of the contraction and antisymmetrizer rules. Verify a nonzero constant and audit the analytic reduction before claiming nonexistence. For `consistent_in_tested_system`, report the search scope, distinct backgrounds and rank. This outcome supplies no AME tensor. For timeout or resource exhaustion, return the logs with the last processed count. Commit compact results with the input commit to the repository and record them in the research log. This job is distinct from the completed direct SMT run.

## Cloud review before dispatch

The returned run at a755064 matches all six artifact hashes and both reported SMT input digests. The mask check found 462 distinct cuts. The two-background pilot checked 21 distinct backgrounds, giving one independent equation and no contradiction. Known AME controls passed for three qubits and four qutrits. On four qubits, the control produced a single signed background giving the nonzero constant −3/16 under the AME assumption. The larger eleven-qutrit enumeration is assigned to the local machine.
