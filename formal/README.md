# Fractional-support gap (Lean 4)

The baseline theorems were **Lean-verified** at commit
`f2459d5c0acff8b554b4399e83e53856f60fcbdb`.
[CI run 46244984838](https://github.com/wareshubham/AME-11-3/actions/runs/46244984838)
reported only `propext`, `Classical.choice`, and `Quot.sound`, with no
`sorryAx`. The later merged baseline at `dc84fce` compiled on Lean 4.19.0
in [workflow run 46261256665](https://github.com/wareshubham/AME-11-3/actions/runs/46261256665).
See the [public technical note](../publications/fractional-support-gap.md).
These historical CI receipts apply to those baseline snapshots.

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
the support has exactly 729 points or at least 761 points. The originating research branch reports that the
point-mass bound and corollary compiled locally on Lean 4.19.0 with
the same three axioms; rebuild the merged file to verify this extension.

The separate AME exclusion of the 729-point case uses Golay uniqueness
and exact phase certificates. [Review of the equality case](../proofs/golay-equality-review.md)

No user-defined axioms or admitted proof placeholders were reported by CI.
Check all axiom reports at the bottom of the file when rebuilding.
The verification does not by itself establish novelty, peer review, or the
separate quantum equality-case exclusion.

Install elan, then run from `formal/`.

```sh
lake update
lake exe cache get
lake env lean AME/FractionalSupport.lean
```

The file prints axiom reports for the general theorem, point-mass
bound, and both ternary support statements. The Lean workflow fails
if the output reports an admitted proof.
