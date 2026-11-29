# The maximizing-product anchor

Assume a normalized AME(11,3) state \(\psi\). Choose a product vector maximizing its squared overlap with \(\psi\). Such a vector exists by compactness of the product of unit spheres. Apply local unitaries to take the maximizer to \(0^{11}\) and choose the phase of \(\psi\) so \(c_0=\sqrt p\) is positive. Among the \(3^{10}\) contractions onto any fixed product basis on ten sites, one has squared norm at least \(3^{-10}\). Optimizing the last factor and using the [product-overlap bound](product-overlap.md) gives \(3^{-10}\le p\le 1/729\).

## First and second derivatives

Write \(z_i\in\mathbb C^2\) for the conjugated coordinates of a trial vector \((|0\rangle+z_i^*|1,2\rangle)/\sqrt{1+\|z_i\|^2}\) on site \(i\). The numerator of its product overlap is a multilinear polynomial in the \(z_i\). Varying only one site at the origin shows all weight-one amplitudes vanish. For the remaining quadratic part, let \(A\) be the symmetric \(22\times22\) matrix whose off-diagonal \(2\times2\) blocks consist of the weight-two amplitudes and whose diagonal blocks are zero. The expansion of the squared overlap is

\[
p+\sqrt p\,\mathrm{Re}(z^T A z)-p\|z\|^2+O(\|z\|^3).
\]

Thus \(\mathrm{Re}(z^T A z)\le\sqrt p\|z\|^2\) for every \(z\). Multiplying \(z\) by a common phase bounds the absolute value as well. Takagi factorization of the complex symmetric matrix \(A\) gives \(\|A\|_{\mathrm{op}}\le\sqrt p\). The weight-two shell mass is \(\|A\|_F^2/2\le 11p\), because each weight-two amplitude appears twice and \(A\) has 22 singular values. These exact constraints apply at the maximizing-product anchor of every pure AME state.

## The cap endpoint

At \(p=1/729\), equality in the nonnegative [Hamming-distance polynomial](product-overlap.md) forces the support of \(\psi\) to lie in shells \(0,5,6,8,9,11\). Interpolating the fixed first five binomial moments on these shells gives masses \(1,132,132,330,110,24\), each divided by 729. Let \(X\) be the twirl of \((|\psi\rangle\langle\psi|)^{\otimes2}\) under the same product unitaries fixing \(|0\rangle\) on both copies and under simultaneous site permutations. Conjugation also preserves the original AME condition and the real anchor, so average \(X\) with its complex conjugate. The resulting operator is real, positive, normalized, and supported on the allowed shells in both copies and on the global copy-symmetric subspace.

The one-copy marginal \(\sigma\) of \(X\) is the diagonal radial distribution with the given shell masses. For any five-set \(J\), ordinary first-copy partial trace gives the exact linear equation

\[
\operatorname{Tr}_{J^c,\mathrm{copy}\,1}X=(I_J/243)\otimes\sigma .
\]

Before twirling, this is the product rule and the AME condition on \(J\). The identity on \(J\) is fixed by the twirl. Likewise, \(p\) is invariant under the anchor symmetry, so contraction by \(|0^{11}\rangle\) on both sides in the first copy gives exactly \(p\sigma\). Swap symmetry yields both equations for the other copy.

For a maximizing anchor with variable \(p\), \(X\) must also satisfy

\[
\langle 0^{11},y|X|0^{11},y\rangle
\ge \langle x,y|X|x,y\rangle
\qquad (x,y\in\{0,1,2\}^{11}).
\]

The inequality holds termwise in the twirl since the rotated \(x\) remains a product vector. At the cap endpoint the same inequality follows from the preceding equations and positivity, including its operator form for arbitrary first-copy product \(\phi\). For any second-copy test vector \(\beta\), the positive first-copy operator obtained by conditioning on \(\beta\) has trace \(\langle\beta|\sigma|\beta\rangle\) and each five-site marginal is proportional to identity. In a product basis containing \(\phi\), its normalized diagonal is five-wise uniform, so the Hamming bound caps that outcome by \(1/729\). If the trace vanishes, the whole conditional operator vanishes. Thus the first-copy contraction against \(\phi\) is bounded above by \(p\sigma\).

## Exact block coordinates

Let \(V=\operatorname{span}\{|1\rangle,|2\rangle\}\) on each site. The two-copy local representation of the unitaries on \(V\) consists of the \(00\) sector, two equivalent copies of \(V\), and the symmetric and alternating squares of \(V\). Its invariant operators have seven rational basis elements: the \(00\) projector, the four matrix units \(E_{ab}\) on the multiplicity-two sector, and twice the symmetric and alternating projectors. Index the single excitations by copy, first copy at index 0 and second copy at index 1. Site permutations make the coefficients depend only on the seven occupation counts.

Swap on the right permutes the two columns of each multiplicity matrix and negates the alternating sector. The script enforces \(XS=X\) for the global swap \(S\) through this coefficient permutation. The shell restrictions set certain coefficients to zero directly. Real transposition permutes \(E_{01}\) and \(E_{10}\). The local partial traces of the seven basis elements in order are \(P_0,2P_0,0,0,P_V,3P_V,P_V\), where \(P_0=|0\rangle\langle0|\) and \(P_V=I-P_0\). These give the exact linear equations in the script.

For fixed occupation of the four local sectors, only the \(k\) single-excitation multiplicities have non-scalar blocks. Permutation invariance on these \(k\) sites gives the usual spin decomposition of \((\mathbb C^2)^{\otimes k}\). One representative of each spin block uses \(b\) copies of the two-site singlet \(01-10\) followed by the symmetric space on \(k-2b\) remaining sites. The basis vectors of that space sum all computational words of each Hamming weight. Their Gram matrix is positive diagonal, so the unnormalized representation tests PSD by congruence. The contribution of one fixed singlet pair to a matrix entry is the count polynomial \(2z_{00}z_{11}-2z_{01}z_{10}\). The remaining coefficients are multinomial counts. This gives integer block maps without Clebsch–Gordan square roots. The endpoint model tests every such original PSD block. It omits partial transpose, additional phase-sensitive conditional inequalities, and the variable-\(p\) portion of the anchored conditions.

The [pilot](../experiments/product_anchor.py) verifies the same block transform and factorization on the exact three-qutrit GHZ state. Its maximum overlap squared is \(1/3\), attained at \(000\). The eleven-qutrit branch separately checks that the radial one-copy endpoint has all five-wise uniform diagonal marginals.

## Exact feasibility at the endpoint

The [recorded rational witness](../experiments/product-anchor-endpoint.output.json) satisfies all 3,258 exact linear equations and all 389 original PSD blocks on 467 coefficient variables. The exact affine system has 126 free coordinates. Removing the common kernel from each affine block dropped 1,162 dimensions and reduced the numerical cones to size at most two. Exact verification uses the original block matrices. The initial numerical run and an unsuccessful rational recovery after kernel reduction are retained in the experiment log. Tighter solver tolerances and rounding in scaled coordinates yielded the verified point.

The verifier also checks the variable-anchor inequalities at the witness. It has \(p=1/729\), two-copy anchor weight \(a_0=p^2\), and no weight-one or weight-two mass. Thus it satisfies \(p^2\le a_0\le(\ell+u)p-\ell u\) for \(\ell=3^{-10}\), \(u=1/729\), and the derivative bounds. It satisfies every computational product-maximality inequality, represented by the 1,365 occupation counts of pairs \((x,y)\). Its exact contraction \(p\sigma\) also satisfies any McCormick inequalities for that product over the full interval. Since the full interval contains this endpoint, a model with just these conditions is feasible. Strengthening the endpoint relaxation precedes any further interval screen.

The exact check needs only the standard library. The optional independent PSD check uses exact matrix ranks and checks all potentially nonzero principal minors with SymPy.

    python -S experiments/product_anchor.py --verify experiments/product-anchor-endpoint.output.json
    python experiments/product_anchor.py --verify experiments/product-anchor-endpoint.output.json --check-minors

## Full-copy partial transpose rejects the recorded point

A genuine two-copy AME twirl is a mixture of product operators across the copy partition, so its transpose on one full copy is positive. To check this for the recorded endpoint witness, conjugate the first local representation. On the two-excitation sector the invariant vector is \(\omega=|11\rangle+|22\rangle\). The trivial representation now has multiplicity two, spanned by \(|00\rangle,\omega\). The single excitations belong to inequivalent representations \(V,\overline V\) and the orthogonal complement to \(\omega\) in the two-excitation sector has dimension three. As before, the one multiplicity-two sector supports exact spin-block reduction. The unnormalized basis vector \(\omega\) changes its coefficient matrix only by a positive congruence.

The [partial-transpose check](../experiments/product_anchor_ppt.py) verifies the local transformation against all 567 entries of the seven local basis matrices. It then uses an exact count convolution for the full transpose and verifies the exact GHZ control. The [recorded endpoint check](../experiments/product-anchor-ppt.output.json) has 34 non-PSD blocks among 535 generated blocks. A separate computational-basis contraction verifies the negative expectation

\[
-66937790497/21351672957963600000000
\]

on a vector with 48 nonzero terms. The vector is a multiplicity singlet on two sites followed by the sum of the weight-two multiplicity vectors on three sites and \(|12\rangle\) on the remaining six sites. The multiplicity coordinates are evaluated physically as \(|00\rangle,\omega/2\), dual to the coefficient basis.

    python -S experiments/product_anchor_ppt.py experiments/product-anchor-endpoint.output.json --output /tmp/product-anchor-ppt-check.json

This rejects the recorded relaxation witness under the full-copy PPT strengthening. A separate solve found an exact rational witness for the full strengthened endpoint model. Attainment of the cap by a pure AME state remains open. [Full-copy PPT feasibility](product-anchor-ppt-sdp.md)
