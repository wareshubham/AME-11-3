# Complete four-copy contraction enumeration

The full system of four-copy contraction equations for the eleven-qutrit AME problem is **consistent over the rationals, with rank 49,400**. The frozen search completed all **165,690** ten-site background orbits. An independent diagram reduction and integer elimination reproduced the full orbit count, consistency, and rank. [Frozen result](../experiments/four-copy-contractions-completion-2026-11-30/result.json) · [Independent replay](../experiments/four-copy-contractions-completion-2026-11-30/independent-verification.json)

The system imposes local four-copy antisymmetrizer identities and the contractions implied by maximally mixed AME marginals. The independent replay found no nonzero constant-only row in its exact elimination. The coefficient matrix and its augmentation therefore have the same rank, and back substitution can satisfy the equations over the rationals. A physical state would also have to realize the moments and satisfy their positivity constraints. The unrestricted existence question remains open. [Derivation and scope](../proofs/four-copy-contraction-equations.md)

| Stage | Wall time | Peak RSS | Exit code |
| --- | ---: | ---: | ---: |
| Frozen search | 5,859.459 s | 2,275,620 KiB | 0 |
| Independent verification | 1,447.775 s | 1,083,236 KiB | 0 |

The search used the registered two-hour limit and 12 GiB address-space cap. Its four-qubit control replayed the exact contradiction \(-3/16\). The independent enumeration generated 6,865,524 normalized backgrounds before reduction and also checked its distinct count by Burnside's lemma. The first independent replay command stopped at a shell redirection error before the verifier ran. The corrected launch completed under the same time and memory limits. [Registration](../experiments/four-copy-contractions-completion-2026-11-30.manifest.json) · [Search log](../experiments/four-copy-contractions-completion-2026-11-30/search.log.gz) · [Verification log](../experiments/four-copy-contractions-completion-2026-11-30/replay.log) · [Launch record](../experiments/four-copy-contractions-completion-2026-11-30/replay-launch-retry.txt)

The verification used the source recorded in the [replay manifest](../experiments/four-copy-contractions-completion-2026-11-30/replay-manifest.txt). It can be repeated from the repository root with a C++20 compiler and Python.

```bash
c++ -std=c++20 -O3 experiments/four_copy_contraction_rows.cpp -o /tmp/contraction-rows
python3 -B experiments/verify_four_copy_contractions.py /tmp/contraction-rows \
  experiments/four-copy-contractions-completion-2026-11-30/result.json
```
