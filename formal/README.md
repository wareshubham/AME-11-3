# Fractional-support gap (Lean 4)

Status: **Lean-verified** at commit `f2459d5c0acff8b554b4399e83e53856f60fcbdb`.
[CI run 46244984838](https://github.com/wareshubham/AME-11-3/actions/runs/46244984838)
compiled both theorems successfully. The axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
See the [public technical note](../publications/fractional-support-gap.md).

The theorem uses real weights scaled by m q^t: each is in [0,1],
each fibre on t coordinates has mass m, and fibres on at most t coordinates
have integer mass. The last two conditions hold for a scaled t-wise uniform
probability law (non-realizable masked keys have zero mass).
The proof uses the minimal nonintegral marginal and a binary branching
argument on its projections; then counts at least one excess support point
in each affected fibre. It is not a finite numerical check of the theorem.

The specialization for 11 ternary coordinates gives 729 or at least 761.
The point-mass bound and the separate exclusion of 729-term AME states are
not formalized here. See ../proofs/fractional-support-gap.md.

Build: install elan, then run from formal/:
  lake update
  lake exe cache get
  lake env lean AME/FractionalSupport.lean

No user-defined axioms or admitted proof placeholders were reported by CI.
Check the two axiom reports at the bottom of the file when rebuilding.
The verification does not by itself establish novelty, peer review, or the
separate quantum equality-case exclusion.
