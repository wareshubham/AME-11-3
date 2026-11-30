# Exact Gram inequalities for the four-copy model

The [overlap model](four_copy_overlap_grams.md) writes each Gram block \(B_h\) as a rational linear function of the sector-count weights. For any fixed integer vector \(v\), the inequality \(v^{\mathsf T}B_hv\ge0\) is therefore a rational linear constraint. The [Lean module](../formalization/Ame11_3/FourCopyPairOverlaps.lean) checks linearity of the quadratic test in the weights.

The search starts with the [conditioned and overlap equations](four_copy_overlap_grams.md), all projection bounds, and the 91 upper bounds from larger marginals. It adds the diagonal Gram tests and rounds negative eigenvector directions to integer vectors. The eigenvectors determine which directions to try. The linear inequalities are calculated from the exact integer test vectors and exact block coefficients. A separator proposed against a saved rational witness is checked for an exact negative value before it is added.

The [certificate](../certificates/four_copy_gram_cuts.json.gz) preserves the test vectors, the number imposed in the recovered model, and the rational weights. Its verifier reconstructs each imposed inequality, checks all original equations and bounds, and tests every full Gram block separately.

```sh
python -S experiments/four_copy_gram_cuts.py \
  certificates/four_copy_gram_cuts.json.gz --verify
```

## Centered conditional state overlaps

Each conditional reduction has trace one. At fixed retained sign profile, it acts on a space of dimension \(d_A=6^{a_+}3^{a_-}\). In real Hilbert–Schmidt coordinates, subtracting \(I/d_A\) from each conditional state subtracts \(1/d_A\) from every Gram entry. Thus the averaged full Gram matrix \(G\) satisfies
\[
G-\frac1{d_A}J\succeq 0,
\]
where \(J\) is the all-one matrix. Site averaging preserves the inequality. The common trace-one inner product and its rank-one lower bound are formalized in Lean.

The all-one term acts only in degree zero of the Boolean-layer decomposition. Every alternating-pair vector of positive degree has coordinate sum zero. A layer \(i\) of the degree-zero basis has coordinate sum \(\binom{\ell}{i}\), so the centered degree-zero block is obtained by subtracting
\[
\frac1{d_A}\binom{\ell}{i}\binom{\ell}{j}
\]
from entry \(i,j\). The verifier checks these centered blocks as a separate diagnostic.

For \(|A|\le5\), the known weighted-row equality already implies the centered inequality whenever \(G\succeq0\). Write \(w\) for the vector of full-pattern probabilities restricted to completions of the retained pattern. Then \(Gw=q_A\mathbf 1\) and \(\mathbf 1^{\mathsf T}w=d_A q_A\). Cauchy--Schwarz for the positive semidefinite form \(G\) gives
\[
v^{\mathsf T}Gv\ \ge\
\frac{(v^{\mathsf T}Gw)^2}{w^{\mathsf T}Gw}
=\frac{(\mathbf 1^{\mathsf T}v)^2}{d_A}.
\]
The centered condition also holds for larger marginals, where only an upper bound on the weighted rows is known.

## Exact result

The recovered rational point has 4,619 positive weights. It passes the 4,603 equations, every projection bound, all 1,882 overlap inequalities, all 91 larger-marginal bounds, and the 414 imposed Gram inequalities. The verifier checks all 182 Gram blocks and finds ten that fail positive semidefiniteness, compared with 27 for the previous witness. Eight of the 72 centered degree-zero blocks also fail.

Ten more quadratic inequalities were generated from the failed blocks. Both a new interior-point solve and a dual-simplex restart from the exact witness's active face reached their time limits. Neither run supplied a certificate for the model with the additional ten inequalities.

The feasibility result above concerns the finite set of imposed linear constraints. The [direct conic follow-up](four_copy_full_gram_sdp.md) gives a rational witness for all full and centered Gram constraints. Unrestricted AME(11,3) remains open.
