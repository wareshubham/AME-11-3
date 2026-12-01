# Exact balanced partial-transpose projection

The full four-copy contraction equations impose no affine restriction on the three retained balanced-cut partial-transpose moments. The two cubic words already reduce to the same variable. The two fourth moments remain distinct. The combined relaxation consisting of the full contraction equations and the tested Hankel and localizing matrices is feasible over the rationals. [Frozen output](../experiments/four-copy-balanced-projection-2026-12-01/projection.json) · [Independent replay](../experiments/four-copy-balanced-projection-2026-12-01/independent-verification.json)

The frozen integer elimination covered all 165,690 background orbits and returned rank 49,400 with no projected rows. The independent reduction confirmed all four raw-word keys and trace factors. After omitting the constant column and the three retained moment columns, elimination modulo the prime 2,147,483,647 gave rank 49,400 over exactly the same number of orbits. This is a lower bound on the rational rank of the restricted column matrix. The full rational rank is 49,400 by the frozen elimination and the earlier independent integer replay. Hence the remaining columns span the full column space over the rationals. At constant one, every rational assignment to the three retained moments extends to a rational solution of the tested linear equations. [Modular rank output](../experiments/four-copy-balanced-projection-2026-12-01/modular-rank.json) · [Full-system integer replay](four-copy-contractions-completion-2026-11-30.md)

| Cut | Dimension | Multiplicities at −1, −1/2, 0, 1/2, 1 | Normalized cubic | Normalized fourth |
|---|---:|---|---:|---:|
| 1 vs. 5 | 729 | 0, 108, 162, 324, 135 | 2/9 | 2/9 |
| 5 vs. 5 | 59,049 | 5,400, 17,388, 13,122, 17,604, 5,535 | 2/729 | 2/9 |

These are spectra in the scaled normalization \(Z=243\rho^{\mathsf T}\). The cubic traces agree after multiplying by the corresponding dimensions. Both finite spectra have exactly the prescribed first and second moments. The replay evaluated all 16 principal minors on each cut, including those of the \(1-Z^2\) localizing matrix, and found them nonnegative. It also checked the moments of a pure state that physically realizes both cuts on a single balanced tripartition with flat block marginals. [Physical control and cross-cut bound](../proofs/balanced-partial-transpose-coupling.md)

This rules out a nonexistence certificate using only these projected scalar moment conditions and the full contraction equations. The rational lift is a moment assignment. A common density operator within each four-copy irrep profile gives stronger necessary constraints linking the balanced traces and paired-swap probabilities. [Joint profile constraints](../proofs/joint-balanced-profile-moments.md)

The frozen job took 1,383.863 seconds at 1,082,868 KiB peak RSS. The independent modular replay took 47.372 seconds at 351,164 KiB peak RSS. Both exited successfully. [Registration and scope](../experiments/four-copy-balanced-projection-2026-12-01.manifest.json)

## Reproduce the independent check

```bash
c++ -std=c++20 -O3 experiments/four_copy_contraction_rows.cpp -o /tmp/balanced-rows
c++ -std=c++20 -O3 handovers/four-copy-balanced-cuts/rank_mod.cpp -o /tmp/balanced-rank
set -o pipefail
/tmp/balanced-rows 11 3 10 | /tmp/balanced-rank \
  216172782217694308 288230376394169585 288230376404993585 > /tmp/balanced-rank.json
python3 -B handovers/four-copy-balanced-cuts/verify.py /tmp/balanced-rows \
  experiments/four-copy-balanced-projection-2026-12-01/projection.json \
  --rank /tmp/balanced-rank.json
```
