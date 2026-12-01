# The outer fourth moment is a paired-swap statistic

The \(5|5\) fourth partial-transpose trace has a direct exact formula in the nine-outcome paired-swap law. It therefore introduces no free balanced trace variable into the common profile model. The same trace is an exact linear observable of the smaller harmonic aggregate law once the conditional antisymmetric reference equations are imposed.

On a labeled \(1+5+5\) partition \(i,J,K\), represent the unscaled trace \(\operatorname{Tr}[(\rho_{JK}^{\mathsf T_K})^4]\) by the copy word \((1,c,c^{-1})\), with \(c\) a four-cycle. Multiply by the global copy cycle to get \((c,c^2,1)\). Global copy conjugation lets us choose \(c=(1324)\), so \(c^2=(12)(34)\). The latter acts diagonally in the simultaneous eigenbasis of the two paired swaps. The cycle \(c\) conjugates the first pair swap to the second and conversely. Its only off-diagonal blocks between paired-swap signs exchange \(-+\) and \(+-\) at \(i\). All other sites are diagonal, so such a block changes the global sign of each swap. It vanishes after compression to the common-copy invariant subspace, where each global sign is positive.

The local irrep projectors are central, so the part of \(c\) that survives this compression is diagonal in the nine outcomes. In the [paired-swap outcome order](four-copy-paired-swap-positivity.md#nine-local-outcomes), its diagonal is
\[
 a=(1,-1,0,0,1,-1,1,0,0).
\]
The four-cycle fixes the trivial line, exchanges the two pair blocks in the standard representation and fixes the first pairing in the two-dimensional representation on pairings. In the sign-twisted standard representation the eigenvalue on the standard equal-sign line flips. The other equal-sign line in the pairing representation has eigenvalue \(-1\).

Write \(m\) for the nine outcome counts and \(r_h\) for the four sign counts, with \(R=r_{-+}+r_{+-}\). A singled-out site with \(a_t\ne0\) has equal signs, so exactly \(R\) of the ten remaining sites have product swap sign \(-1\). Averaging the product of those signs over the five sites in \(J\) gives the finite sum
\[
 K(R)=\sum_{j=\max(0,R-5)}^{\min(5,R)}
       (-1)^j\binom Rj\binom{10-R}{5-j}.
\]
It follows that the contribution per unit of mass in orbit \(m\) is
\[
 g(m)=\frac{K(R)}{11\binom{10}{5}}\,(m_0-m_1+m_4-m_5+m_6).
\]
The formula is invariant under exchange of the copy pairs. It is an operator identity after compression and site averaging, so it holds within each profile. The profile's unscaled outer fourth trace contribution is \(\sum_m g(m)q_m\), summed over the detailed exchange orbits of that profile.

For the global sum, the [antisymmetric reference equation](four-copy-antisymmetric-reference.md) makes the conditional mean of \(m_5\) equal to \(2r_{--}/3\) for each sign shape. Since \(m_5+m_6=r_{--}\), replace \(m_6-m_5\) by \(-r_{--}/3\) when summing over the detailed law. The coefficient is then constant on the aggregate class, whose labels retain \(r,m_0,m_1,m_4\). For any exact aggregate law with masses \(p\), define
\[
 v=243^2\sum_\eta p_\eta\,
     \frac{K(R_\eta)}{11\binom{10}{5}}\,
     \left(m_{0,\eta}-m_{1,\eta}+m_{4,\eta}-\frac{r_{--,\eta}}3\right).
\]
If that law comes from an AME(11,3) state, \(v\) is the site-averaged normalized \(5|5\) fourth moment. The [complementary Choi Gram identity](partial-transpose-fourth-moment.md) and its [bounds](balanced-partial-transpose-coupling.md) give the rational linear interval \(1/6\le v\le1/3\). A violation is an exact exclusion of the aggregate law, even without reconstructing a detailed lift.

The [strict average Fourier gap](three_copy_tripartition_gap.md) sharpens the upper bound to \(v<1/3-59049\cdot10^{-40}\), since \(v=3^{10}e_{1,5,5}\). This strict bound separates the exact endpoint laws even when a numerical solver treats the two upper bounds as equal. [Exact endpoint exclusions](../results/four-copy-outer-fourth-retry-2026-12-01.md)

The [implementation](../experiments/four_copy_outer_fourth.py) uses the displayed finite sum. The [exact control](../experiments/verify_four_copy_balanced_profile.py) independently evaluates the permutation diagonal and compares its lifted outer fourth column against all Gram rows on the priority rank-40 profile \((4,1,2,4)\) and on an eleven-site rank-one profile.
