# Fractional-support gap (Lean 4)

Status: **uncompiled proof draft**, not a verified theorem. The Lean executable
was not available in the authoring environment. CI must successfully compile
the file before any verification claim is made.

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

No user-defined axioms or admitted proof placeholders are intended. Check the
compiler output of the two axiom reports at the bottom of the file. Do not
merge until the proof builds without admissions and the hypotheses have been
independently checked.
