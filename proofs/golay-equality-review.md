# Review of the 729-term exclusion

Reviewed against the research notes at `dc84fce`. The exclusion applies in
every local product basis of a hypothetical pure AME(11,3) state.

1. **Equality forces a perfect ternary code.** In a product measurement
   every five-site marginal is uniform. The nonnegative degree-five
   Hamming-distance polynomial bounds each point mass by 1/729.
   With exactly 729 positive masses, all saturate the bound. At every
   reference word in the support, the polynomial therefore vanishes on
   all other support words, whose distances lie in `{5,6,8,9,11}`.
   The radius-two balls are disjoint and have 243 points each, so the
   729 balls partition all 3¹¹ words.
   [Point-mass and equality argument](product-overlap.md)
2. **The uniqueness input covers arbitrary codes.** Delsarte and
   Goethals' uniqueness result concerns unrestricted codes with the
   Golay parameters. The linked parameter-specific proof starts with an
   arbitrary subset of `F₃¹¹` of size 729 and minimum distance five.
   Its translations, coordinate permutations, and symbol permutations
   are Hamming isometries and act as local basis permutations and site
   relabelings on the AME equations. The replayed generator search
   constructs 729 distinct words with minimum distance five, giving a
   representative. The publisher blocked direct access to the article
   text. The scope was checked against its bibliographic record and the
   parameter-specific argument.
   [Delsarte and Goethals](https://doi.org/10.1016/0012-365X(75)90047-3) ·
   [Parameter-specific argument](https://math.stackexchange.com/questions/4456224/uniqueness-of-the-ternary-golay-codes)
3. **The rectangle map reduces arbitrary phases to ternary phases.**
   Every interacting block is 3 × 3 with equal-modulus entries.
   Three unit row ratios summing to zero differ pairwise by cube roots
   of unity. Thus the rectangle data of an AME phase lie in the
   order-three subgroup. The exact replay gave rank 704 both over the
   rationals and modulo three, over 66 cuts. Hence every nonzero Smith
   factor is a unit modulo three, allowing any attainable order-three
   rectangle data to be lifted to ternary phases. Matching rectangle
   data changes a block only by row and column phases, preserving its
   orthogonality. Singleton-row blocks already have the required row
   norm.
   [Continuous phase proof](golay-continuous.md)
4. **The ternary certificate exhausts the required even parts.** Row
   and column sum equalities are necessary over F₃, and inversion
   preserves the system. The exact replay gave rank 342 on 365 even
   variables. Constants and the 21 independent homogeneous quadratics
   account for 22 of the 23 kernel dimensions. If the even part is
   quadratic, its centered mixed differences would make the pure
   quadratic state AME, contradicting the stabilizer distance bound.
   Danielsen's Section VI explicitly excludes distance six at length
   eleven for trace-Hermitian self-dual additive codes, the code class
   corresponding to pure qutrit stabilizer states. The Singleton
   bound excludes greater distances. For a nonzero coefficient of
   the remaining basis vector, complex conjugation reduces the two
   possible coefficients to one. The quadratic corrections
   have image dimension ten across the 66 cuts. The replay exhausts
   all 59,049 vectors in the resulting affine coset and finds none
   with every coordinate nonzero, a necessary condition for row
   orthogonality. This argument uses only the even kernel and the
   centered differences, so the degrees of odd terms are immaterial.
   [Even kernel and exhaustion](golay-even-phase.md) ·
   [Quadratic case](affine-support-phases.md) ·
   [Danielsen, Section VI](https://arxiv.org/abs/1106.2428)

Replayed `research/product_overlap.py`, `research/golay_continuous.py`,
and `research/golay_quartic.py` successfully. Combining the exclusion
with the classical support dichotomy yields a lower bound of 761 terms
in every product basis, conditional on AME existence. The Golay
reduction and phase certificates are outside the Lean formalization.
