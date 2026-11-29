# Full nine-label mixed moments of an archived three-copy witness

The [swap-refined realignment model](three_copy_realignment.md) constrains the expected count of three coarse local labels, together with the full ket and bra swap-pattern law. This follow-up keeps all nine labels in each five-site moment. It tests the fixed rational [factorized three-copy PPT witness](../certificates/three_copy_factorized_ppt_extension.json).

## Necessary fine-label equations

Write \(Y=\rho^{\otimes 2}\) for a hypothetical AME pure-state projector \(\rho\). The local operator space of the vectorized \(Y\) is the direct sum of the trivial, adjoint, and remaining representations in each swap block. Choose the following labels in this order:

| Label class | Swap block | Rank |
| --- | --- | ---: |
| Trivial | \(SS\) | 1 |
| Trivial | \(AA\) | 1 |
| Adjoint | \(SS\) | 8 |
| Adjoint | \(AA\) | 8 |
| Adjoint | \(SA\) | 8 |
| Adjoint | \(AS\) | 8 |
| Other | \(SS\) | 27 |
| Other | \(SA\) | 10 |
| Other | \(AS\) | 10 |

The ranks sum to 81. On at most five sites, each of the four replicas in the vectorization has maximally mixed marginal. Therefore measuring these nine local projectors on five sites gives independent labels with probabilities \(d_i/81\), where \(d_i\) is the corresponding rank. After averaging over sites, let \(w_c\) be the probability of an eleven-site count vector \(c\in\mathbb N^9\). For every count vector \(k\) of size five, require
\[
\sum_c w_c \prod_i\binom{c_i}{k_i}
= \binom{11}{k_0,\ldots,k_8,6}\prod_i(d_i/81)^{k_i}.
\]
There are 1,287 such equations. Counts of smaller size follow by summing over size-five extensions: every selected lower-order labeled subset of size \(d\) occurs in \(\binom{11-d}{5-d}\) choices of a size-five subset.

Group each count vector into its four swap blocks. The weight of each shape is fixed by the ket and bra swap laws, which are independent in the unaveraged vectorization. Equal-weight labeled swap patterns have the same known probability from the two-copy purities. The six all-trivial counts, one for each positive coincident ket and bra swap pattern shape, have additional fixed weights from the blockwise projection of \(X_2\). Positive realignment demands apply to 860 fine-label counts. For the six-label count \(c'\) involving only the trivial and adjoint labels, the lower bound is
\[
w_{(c',0,0,0)}\ \ge\ \binom{11}{c'}\frac{8^{2s}\alpha_{c'}}{q_s},
\]
where \(s\) is the total adjoint count, \(\alpha_{c'}\) is the squared norm for one labeled count word from the exact swap transform, and \(q_s\) is the known one-copy sector mass. This retains the refined demands before aggregating over coarse label counts. The fixed all-trivial weights agree exactly with their demands.

## Certificate format

The [checker](../experiments/three_copy_fine_budget.py) subtracts the rational lower bounds, so the remaining unknown masses are nonnegative. It constructs an integer column for each allowed count. A column contains its swap-shape indicator and the multiset binomial coefficients for every observed size-five count. During numerical search it scales each variable by its swap-shape mass and normalizes rows by their unshifted target. The exact checks use the original unscaled equations.

A feasible certificate records a basis of selected count columns and equation rows. Exact rational solution of that square subsystem recovers masses, then the verifier checks nonnegativity and all of the original equations. This stores a compact basis even when the recovered masses have large denominators. A separator certificate instead gives rational row multipliers whose value on every allowed column is nonnegative and whose value on the residual right hand side is negative. Both checks apply only to these necessary conditions for the archived witness.

## Exact outcome

The model has 18,984 free mass cells and 91 positive swap shapes. A registered dual-simplex solve reached its time limit. The registered interior-point retry supplied a basis of 1,322 columns. Rational recovery from that basis succeeds and gives a nonnegative law. The original unscaled equations pass exactly, together with all 860 realignment demands. An independent integer count of labeled site subsets checks all 2,002 moments of degrees zero through five and all 91 swap-shape totals. [Rational basis certificate](../experiments/r04l-fine-moments-ipm.output.json) · [Verification log](../results/experiments.jsonl)

Run the exact verifier with `python-flint` installed from the repository root.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_fine_budget.py \
      certificates/three_copy_factorized_ppt_extension.json \
      --verify experiments/r04l-fine-moments-ipm.output.json

The archived three-copy witness therefore survives the full nine-label moment test. The rational law is feasible for these count constraints. Unrestricted AME(11,3) remains open.
