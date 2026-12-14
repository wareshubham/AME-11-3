# FE-09 verification record

Research cutoff [a55b6ea](https://github.com/wareshubham/AME-11-3/commit/a55b6ea550b626dff16ae688aa13061897355856). The [report](finite-erasure-bounds.md) states finite theorems. Use the release source for the Lean files. The research cutoff predates these checks.

## Proof replay

From the release root with Elan, Bash and Python 3 installed, run

~~~sh
(cd formal && lake exe cache get)
bash publications/check-december.sh
~~~

The standalone check uses Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b from the [locked environment](../formal/lake-manifest.json). It checks source copies with the corresponding axiom queries, treats warnings as errors and scans for shortcuts. The [audit transcript](december-axioms.txt) covers 33 public declarations with dependencies limited to propext, Classical.choice and Quot.sound. Tested using a clean source export with the pinned dependency cache. No precompiled project proofs are needed.

| FE-09 | Checked statements | Boundary |
|---|---|---|
| 1 | [CubicEndpointSpectrum](../lean/AME113Results/CubicEndpointSpectrum.lean) proves nonnegativity, the endpoint spectrum, rounding error and rank threshold. | Input is a real list with the stated trace data. |
| 2 | [ErasureBounds](../lean/AME113Results/ErasureBounds.lean), integer_gap | The change of variables and physical odd-moment formulas remain in the written proof. The fractional improvement has a separate numerical-data replay using rational arithmetic. |
| 3 | [PredictionPackingBounds](../lean/AME113Results/PredictionPackingBounds.lean), four point caps and aggregate_prediction_losses | The finite statements use raw moments. Product predictions and the reduction to these moments are analytical inputs. |
| 4 | [BalancedContractions](../formal/AME/BalancedContractions.lean), forward and converse, plus traced_square, purity_saturation, reference_flatness and matched_tests in ErasureBounds | Lean proves the table contraction criterion from consistent reductions, Hermiticity and trace one. The tensor-to-table factorization, matching, Gram bounds and purification have written proofs. The full fixed-reference optimization equivalence is not a Lean theorem here. |
| 5 | ErasureBounds.child_square_bound | Positivity with the specified entries is a hypothesis. The construction of the vectors is external. |
| 6 | ErasureBounds.reflection_cut, archived_residual and pinned_impossible | The row and closure are premises. Python reconstructs them independently of the optimizer. |

A second [Lean 4.33.1 audit](december-axioms-433.txt) reproduced the same dependencies for all 33 declarations. The three research modules built using Lake with --wfail. The balanced contraction file was checked directly against the same Mathlib version with warnings treated as errors. The wider [research package workflow](https://github.com/wareshubham/AME-11-3/actions/runs/49184760673) passed on commit 882cbb7 with Lean 4.33.1. It scanned 228 source files and audited 239 declarations. That package includes the 31 research declarations above. The two BalancedContractions results belong to the separate formal package and were checked independently. See [November records](verification-2026-11-30.txt) for the preceding publication cycle.

## Certificate replay

Follow the [installation and replay steps](../START_HERE.md#reproduce-the-stopping-point). The [script](replay-frontier.sh) was run on a clean export of the research snapshot with Python 3.12.14, NumPy 2.3.5, SciPy 1.17.0, Clarabel 0.11.1 and GCC 14.2. The [captured output](december-replay.txt) records the following results.

- The raw reflection replay reconstructed the archived JSON byte for byte, including the lower bound 177187327/3000000000. It excluded 51 sampled row occurrences and tightened 393 diagonals.
- The supported assignment reproduced its archived exact positivity checks. There is no conflict between these two outcomes because the second model omits the fourth coordinate of the obstruction.
- The fractional spectral replay reproduced the JSON byte for byte. It checked 46 atoms, 324 minors and 36 endpoint comparisons with zero failures. This is a standalone scalar control.
- All eight evaluator regression tests passed with `python3 -m unittest discover -s evaluator/tests`.

Verify the [checksums](december-sha256.txt) from the repository root with `sha256sum -c publications/december-sha256.txt`. The digest list covers the report sources, proof modules and key replay artifacts. Generated PDFs may be recompiled by the main-branch typesetting workflow. The [tagged PDF](https://github.com/wareshubham/AME-11-3/blob/lean-results-v1.1.0/publications/finite-erasure-bounds.pdf) is included in the source archive. Its SHA-256 is `fbe17e39361aabf2047d228d567886f06ff961c817e73006ada6eaaa32a5f2ac`. The automatically recompiled main PDF has the same extracted text.
