# Fractional-support gap (Lean 4)

The merged baseline at `dc84fce` compiled on Lean 4.19.0. The axiom
reports for `fractional_support_gap` and `ternary_support_gap` list
`propext`, `Classical.choice`, and `Quot.sound`.
[Baseline workflow run](https://github.com/wareshubham/AME-11-3/actions/runs/46261256665)

The general theorem assumes scaled real weights in [0,1], mass `m`
on each `t`-coordinate fibre, and integer mass on fibres of order
at most `t`. Its proof counts the distinct projections of a minimal
nonintegral marginal to bound the excess support.

`five_wise_uniform_ternary_support_gap` states the dichotomy directly
for nonnegative weights with mass 1/243 on every five-site fibre.
These masses force normalization. The proof derives the point-mass
bound using a degree-five Hamming-distance polynomial and obtains the
lower-order integrality conditions by summing five-site fibres. It
then scales by 729 and applies `ternary_support_gap` to conclude that
the support has exactly 729 points or at least 761 points. The
point-mass bound and corollary also compiled locally on Lean 4.19.0
with the same three axioms.

The separate AME exclusion of the 729-point case uses Golay uniqueness
and exact phase certificates. [Review of the equality case](../proofs/golay-equality-review.md)

Install elan, then run from `formal/`.

```sh
lake update
lake exe cache get
lake env lean AME/FractionalSupport.lean
```

The file prints axiom reports for the general theorem, point-mass
bound, and both ternary support statements. The Lean workflow fails
if the output reports an admitted proof.
