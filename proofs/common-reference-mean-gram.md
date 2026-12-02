# An operator bound on the mean Choi Gram at one reference

Fix one reference qutrit of a hypothetical AME(11,3) state. Average the traceless Choi Grams \(G_J\) of its 252 labeled five-sets in the same physical postselection convention and write
\[
 \bar G=\frac1{252}\sum_J G_J,\qquad K=\bar G-I_8/4.
\]
In an orthonormal Hermitian traceless basis \(E_a\) under normalized trace, put \(\mathcal C(K)=\sum_{a,b}K_{ab}E_a\otimes E_b\). The following is a linear matrix inequality on the mean Gram:
\[
 0\preceq \tfrac12 Q_+-7\mathcal C(K),
\]
where \(Q_+\) is the symmetric projector on two reference copies. In particular,
\[
 \|K\|_{\rm HS}^2\le \frac5{294},
 \qquad
 \operatorname{Var}_{x}\left[\frac1{252}\sum_J d_J(x)\right]\le\frac1{588}.
\]
Here \(d_J(x)\) is the normalized conditional purity defect from the [common-reference covariance theorem](common-reference-purity-covariance.md).

## Identifying the operator

Let \(T\) be the [all-antisymmetric compression](conditional-antisymmetric-map.md) on the two logical copies. Put \(M=6912T\). Then \(M\succeq0\), it is supported on \(Q_+\), and \(\operatorname{Tr}_2M=I_3\). In particular \(\operatorname{Tr}M=3\). The conditional purity calculation gives, for every unit ray \(x\),
\[
 \frac1{252}\sum_J d_J(x)
   =\frac47-\frac17\langle xx|M|xx\rangle.
\]
The balanced Choi expansion gives the same function as \(\sum_{a,b}\bar G_{ab}\langle x|E_a|x\rangle\langle x|E_b|x\rangle\). Since \(\sum_a\langle x|E_a|x\rangle^2=2\) for a pure qutrit ray, this equals \(1/2+\langle xx|\mathcal C(K)|xx\rangle\).

The map \(\mathcal C(K)\) is supported on the symmetric subspace. It commutes with swap \(F\) by the symmetry of \(K\). Its own partial trace vanishes by tracelessness of the \(E_a\). Moreover \(\operatorname{Tr}_2[F\mathcal C(K)]=\sum_{a,b}K_{ab}E_bE_a=0\) by the zero-contraction identity for centered Grams. Therefore the antisymmetric block also has zero partial trace. On \(\wedge^2\mathbb C^3\), partial trace is injective: in the Levi-Civita basis it maps a matrix \(B\) to \((\operatorname{Tr}(B)I-B^{\mathsf T})/2\), as in the [antisymmetric reference calculation](four-copy-antisymmetric-reference.md). The antisymmetric block is consequently zero.

The two expressions for the purity function now give
\[
 M=\tfrac12 Q_+-7\mathcal C(K).
\]
Indeed a matrix supported on the symmetric subspace is determined by its expectations on \(x\otimes x\). A zero expectation for every unit \(x\) extends by homogeneity to arbitrary \(x\). The independent monomials of degree two each in \(x\) and its conjugate then give all symmetric matrix elements.

## Quantitative consequences

The operator basis normalization gives \(\|\mathcal C(K)\|_F^2=9\|K\|_{\rm HS}^2\). Since \(M\) is positive of trace three, \(\operatorname{Tr}(M^2)\le9\). Thus
\[
 441\|K\|_{\rm HS}^2
   =\|M-\tfrac12 Q_+\|_F^2
   =\operatorname{Tr}(M^2)-\tfrac32\le\tfrac{15}2.
\]
The covariance identity gives the variance of the average purity defect as \(\|K\|_{\rm HS}^2/10\), proving both bounds. This also gives the following constraint on the variation among the labeled Grams:
\[
 \frac1{252}\sum_J \|G_J-\bar G\|_{\rm HS}^2
 \ \ge\ 9\left(\frac1{252}\sum_J v_J-\frac16\right)-\frac5{294}.
\]
It follows by expanding the squared norms around the mean and using the [outer fourth identity](partial-transpose-fourth-moment.md) on each cut. Thus a higher outer fourth-moment average requires the labeled Grams to vary more among the cuts, while their mean stays close to \(I_8/4\). The bound holds separately at every reference of an unrestricted candidate.

The same identity also gives the operator interval
\[
 \frac3{14}I_8\preceq\bar G\preceq\frac{13}{42}I_8.
\]
In fact, for unit traceless Hermitian \(H\) with \(\tau_3(H^2)=1\), the coefficient pairing with \(K\) is
\[
 \langle H,KH\rangle_{\tau_3}
 =\frac1{63}\left(\frac34-\operatorname{Tr}[M(H\otimes H)]\right).
\]
Here the \(3/4\) comes from \(\operatorname{Tr}[Q_+(H\otimes H)]=\operatorname{Tr}(H^2)/2=3/2\). Cauchy–Schwarz under the positive functional \(\operatorname{Tr}(M\,\cdot)\) bounds the absolute value of \(\operatorname{Tr}[M(H\otimes H)]\) by three, since both marginals of \(M\) are \(I_3\). Thus the quadratic form for \(K\) lies in \([-1/28,5/84]\), giving the interval after adding \(I_8/4\).
