# Arbitrary phases on the Golay support and a gap above 729 terms

Use the code and interacting cuts of golay-even-phase.md. In additive
phase notation T=R/Z, let A send a phase vector to all its translated
rectangle differences Delta_d Delta_e for the chosen step on either side
of each cut. Each nontrivial block is a 3 by 3 matrix of equal magnitudes.
Orthogonal rows require their three ratios to be an equilateral triple,
so every elementary rectangle difference is in the order-three subgroup
of T. Conversely, preserving every elementary rectangle difference of a
given phase assignment preserves orthogonality of its block: the ratio of
the two assignments has zero mixed differences, hence factors into row
and column phases on each connected 3 by 3 grid. Singleton-row blocks
require only the already fixed magnitudes.

Over characteristic zero the kernel dimension of A can be counted using
characters of the additive message group F3^6. On character k each
difference operator multiplies by (omega^(k.d)-1)(omega^(k.e)-1).
Exactly 25 characters vanish under every operator. The rational rank
is therefore 704. Direct modular elimination on all 48114 integer rows
gives rank 704 also over F3. The script golay_continuous.py computes
both counts using the physical cut partitions. In the integer Smith
normal form of A every nonzero diagonal entry is therefore coprime to 3.

Suppose arbitrary phases theta give an AME on this support. The target
A theta consists of order-dividing-three entries. Integral invertible row
and column operations preserve the order-three subgroup in a torus.
After putting A in Smith form, the transformed target is zero in every
zero row (since a preimage exists), and each other equation s*x=y has a
solution in the order-three subgroup, since s is invertible modulo three.
Choose zero on free coordinates and undo the column operations. This
gives ternary phases with exactly the same rectangle differences, already
excluded by the finite enumeration. This proves the arbitrary-phase
exclusion for this support.

Every equality-case support from product-overlap.md is a ternary
(11,729,5) code. Unrestricted Golay uniqueness identifies it with the
tested code up to Hamming equivalence, including site and independent
symbol permutations. These relabelings preserve the AME equations.
Consequently exactly 729 terms are impossible in any product basis.
[Delsarte and Goethals, Discrete Mathematics 12 (1975), 211–224](https://doi.org/10.1016/0012-365X(75)90047-3).
[Explicit ternary parameter statement and proof](https://math.stackexchange.com/questions/4456224/uniqueness-of-the-ternary-golay-codes).

## The next five support sizes

Let N=729+k with 1 <= k <= 5 in a product basis. Every positive
probability is at most 1/729. Call entries of smaller positive weight
unsaturated. There must be at least k+1 unsaturated strings: otherwise
at least 729 saturated strings already use the full probability mass.
For every five-site projection each of its 243 fibers has mass 3/729
and needs at least three strings. Any fiber containing an unsaturated
string needs at least four. There are only k excess strings beyond the
three-per-fiber baseline, so unsaturated strings project to at most k
different values on every five sites.

Choose k+1 unsaturated strings. Starting with no coordinates, whenever a
pair has the same projection choose one coordinate on which that pair
differs. This increases the number of distinct projections at least once
per step, so at most k sites distinguish all k+1 strings. Enlarge to
five sites. This contradicts the fiber count. Thus 730 through 734 are
also excluded, giving a support lower bound of 735 in every product basis.
This final counting step uses only the point-mass bound and five-wise
uniformity. Independent review of the combined argument is pending.
