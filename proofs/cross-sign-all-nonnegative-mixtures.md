# A finite certificate for all nonnegative cross-sign mixtures

The [joint retained-word Gram](cross-sign-retained-word-gram.md) was checked on outside vectors supported on one or two masks. It can be tested on every nonnegative outside vector using a sufficient coefficientwise criterion. The criterion applies to a fixed concrete completion.

Write \(L(z)\) for its centered layer-indicator Gram, and \(d_i(z)\) for the within-layer difference at each repeated layer. All entries are homogeneous quadratic polynomials in the outside coefficients \(z_B\). Write their symmetric coefficient tables as \(L_{BC}\) and \(d_{i,BC}\), using the ordered expansion \(\sum_{B,C}z_Bz_C L_{BC}\). If
\[
 L_{BC}\succeq0,\qquad d_{i,BC}\ge0
\]
for every pair of outside masks \(B,C\), then both tests pass for all \(z\ge0\). Indeed the expansions are nonnegative combinations of their coefficients. The coefficientwise conditions are sufficient; a failed coefficient alone does not give a failing nonnegative vector.

For the explicit [archived completion](cross-sign-degree-inequalities.md#exact-degree-result-and-a-constructive-follow-up), there is a simpler check when \(B\ne C\). The centering term only involves \(z_B^2\), so the mixed coefficients agree with the uncentered ones. Their layer-indicator matrices have zero row sums by the exact degree equations: at a given layer the off-diagonal outside coefficient of the flat target vanishes. The outside overlap entries \(U_i^{BC}\) are nonnegative. The only nonzero off-diagonal layer entries come from edges \(02\) and \(26\), and their mixed coefficients are respectively \(-U_0^{BC}/15\) and \(-U_6^{BC}/15\), up to the positive layer-size multipliers. The other off-diagonal layer coefficients vanish. A symmetric zero-row-sum matrix with nonpositive off-diagonal entries is positive semidefinite, by expanding its quadratic form as a nonnegative sum of squared coordinate differences. This covers every \(L_{BC}\) with \(B\ne C\).

For a repeated layer other than weight two, the mixed coefficient of its edge is \(-U_i^{BC}/(n_i-1)\), so the within-layer difference is nonnegative. For weight two, the difference is
\[
 d_{2,BC}=\frac{225U_2^{BC}-U_0^{BC}-U_6^{BC}}{210}.
\]
Thus a check of this scalar for all distinct even outside masks, together with the already tested unit vectors, suffices to verify the archived completion on the entire nonnegative cone. The centered Gram includes the pair purity caps, since the latter are principal submatrix inequalities of the uncentered retained-word Gram.

## Registered exact replay

Use the four-copy count law and explicit completion pinned by the [previous degree audit](cross-sign-degree-inequalities.md#registered-exact-test). Compute the unnormalized overlaps with the same raw count ordering and exchange characters. Check overlap nonnegativity and the weight-two inequality for every distinct even outside pair. The labeled unit-vector tests were already checked by the [exact retained-word control](cross-sign-retained-word-gram.md#removing-the-known-projector-components). Use one process, no seed, exact fraction arithmetic, a 120-second wall bound and a 1 GiB address-space cap. Retain all failed coefficient patterns. A pass certifies these mixture tests for this completion alone.

## Exact replay result

Every one of the 840 required off-diagonal overlap signs is nonnegative. All 120 distinct pairs of even outside masks satisfy the weight-two coefficient inequality. The four-copy certificate blob was a84db1822b548af4e49cb5417734cb6fd70ba7fe, and the exchange characters were reconstructed from the original count model. Together with the pinned unit-vector results, this proves that the archived explicit completion passes the centered retained-word Gram and all pair purity caps for every nonnegative outside mixture. This is stronger than the unit and two-word control. The archived diagonal law still fails the separate variance equality, and the result does not produce a common resolved four-copy state.
