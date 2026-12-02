# One cubic endpoint fixes six neighboring Fourier energies

For a six-site set \(D\) of a hypothetical AME(11,3), let \(P=m\rho_D\), where \(m=243\). For each \(j\in D\), use the partition \(j,D\setminus\{j\},D^c\). Write \(G_j\) for the traceless Choi Gram of that partition and \(v_j=\tau_{m^2}[(m\rho_{j^c}^{\mathsf T_{D^c}})^4]\) for its outer fourth moment, where \(\rho_{j^c}\) is the ten-site marginal. If the normalized cubic partial-transpose moment at one site \(i\in D\) is zero, then
\[
 G_j=\tfrac14 I_8,\qquad v_j=\tfrac16\qquad\text{for every }j\in D.
\]
In particular all six neighboring projector pairs at \(D\) are noncommuting. If instead the cubic moment \(\varepsilon_i=\tau_{3m}[(P^{\mathsf T_i})^3]\) is below \(3/(16m)\), then
\[
 0\le v_j-\tfrac16\le \tfrac{512}{9}\,\varepsilon_i\qquad\text{for every }j\in D.
\]
The key feature is that the right-hand side concerns site \(i\) and bounds the Fourier energies for all six choices of \(j\).

## The Choi Gram from a local commutator

For a traceless Hermitian \(H\) on \(j\), write \(\|H\|_{2,\tau_3}^2=\tau_3(H^2)\). Let \(\widetilde G_j\) denote \(G_j\) conjugated by the transpose on the qutrit operator space. Then
\[
 \|[P,H_j]\|_{2,\tau_{3m}}^2
 =\tfrac23\left(\tau_3(H^2)-\langle H,\widetilde G_jH\rangle_{\tau_3}\right).
 \tag{1}
\]
Indeed, in the [Choi expansion](parent-commutator-energy.md), normalized trace over the five other sites of \(P H_j P\) is \(\frac19\sum_{a=0}^8\lambda_a Y_a H Y_a\). The qutrit Cayley–Hamilton calculation in the [open fourth-moment formula](partial-transpose-open-moments.md#computing-the-fourth-moment-matrix-from-the-six-site-reduction) identifies this with \(\widetilde G_j(H)/3\). Expanding the squared commutator and using \(P^2=P\) and \(\operatorname{Tr}_{D\setminus\{j\}}P=(m/3)I_j\) gives (1).

## Transfer through the erasure projection

At the exact endpoint, \(R=(I-2P^{\mathsf T_i})/3\) is the [erasure-code projector](zero-cubic-erasure-code.md) of rank \(m/3\). Its compression of every traceless single-site operator is zero, since the representation after erasure has a maximally entangled pair between the erased site and a factor of the survivors. Also \(\operatorname{Tr}_{D\setminus\{j\}}R=(m/9)I_j\). Thus
\[
 \|[R,H_j]\|_F^2=2(m/3)\tau_3(H^2).
\]
For \(j\ne i\), transposing \(i\) commutes with taking the commutator on \(j\). For \(j=i\), it reverses that commutator and transposes \(H\). Frobenius norm is invariant under the partial transpose, and transposing \(H\) preserves its squared norm. Therefore \(P=(I-3R^{\mathsf T_i})/2\) gives \(\|[P,H_j]\|_{2,\tau_{3m}}^2=\tau_3(H^2)/2\) at every \(j\). Substitution in (1) proves the Gram claim. The linked [outer fourth identity](partial-transpose-fourth-moment.md) gives \(v_j=1/6\). The commuting endpoint requires \(v_j=1/3\), by the shared-qutrit commutator identity.

## A direct bound in the near-zero case

The one-site partial trace of \(R^2\) agrees with that of \(R\) on each \(j\in D\), even when \(R\) is not a projection. To see this, write \(Z=P^{\mathsf T_i}\) and use \(R^2-R=(-2I+2Z+4Z^2)/9\). The [square partial-trace identity](partial-transpose-open-moments.md#positive-cubic-block-marginals) gives the same partial traces for \(Z^2\) and \(Z\) both on \(i\) and on its five-site complement, since \(P^2=P\). After further tracing onto any \(j\), both normalized partial traces are \(I_j/3\). Thus the one-site normalized partial trace of \(R^2-R\) vanishes. Also \(\operatorname{Tr}R^2=m/3=r\).

For traceless Hermitian \(H\) with \(\tau_3(H^2)=1\), write \(H'=H\) if \(j\ne i\) and \(H'=H^{\mathsf T}\) if \(j=i\). Expanding the squared commutator with \(R\), and then using (1) and the commutator transpose rule, yields the exact formula
\[
 \langle H,(\widetilde G_j-I_8/4)H\rangle_{\tau_3}
   =\frac{9}{4m}\operatorname{Tr}(R H'_j R H'_j).
 \tag{2}
\]
Indeed \(\tau_{3m}(R^2(H'_j)^2)=1/9\), so the commutator with \(P\) has normalized squared norm \(1/2-(9/2)\tau_{3m}(R H'_j R H'_j)\).

Use the [rank-preserving spectral rounding](partial-transpose-zero-stability.md#rounding-the-partial-transpose) to obtain \(Q\) of rank \(r\) with \(b=\|R-Q\|_F\le(4/3)\sqrt{m\varepsilon_i}\). Choose an orthonormal basis of its range and form the square column matrix \(W_j\) as in the [erasure recovery proof](near-zero-cubic-erasure-recovery.md). The matrix of the compression of \(H'_j\) in that basis is a contraction of \(W_j^\dagger W_j-I\) against \((H')^{\mathsf T}\) on the three-dimensional column label, divided by three. This follows by writing the compressed entries as \(\sum_{\ell,\ell'} H'_{\ell\ell'}\langle w_{\ell a},w_{\ell' b}\rangle\); the identity part vanishes since \(H'\) is traceless. Cauchy–Schwarz and \(\|H'\|_F=\sqrt3\) give
\[
 \|QH'_jQ\|_F\le \|W_j^\dagger W_j-I\|_F/\sqrt3\le3b.
\]
The last inequality uses that \(W_j\) is square, so the Frobenius distance of its two Gram matrices from identity is the same, and \(\|W_jW_j^\dagger-I\|_F\le3\sqrt3\,b\).

Finally \(\|H'\|_\infty\le\sqrt2\) by tracelessness and \(\|R+Q\|_F\le2\sqrt r\). By cyclicity of trace and Cauchy–Schwarz,
\[
 \left|\operatorname{Tr}(R H'_j R H'_j)-\operatorname{Tr}(Q H'_j Q H'_j)\right|
 \le \|R-Q\|_F\,\|H'_j(R+Q)H'_j\|_F\le4b\sqrt r.
\]
The second trace in the difference is \(\|QH'_jQ\|_F^2\). Equation (2) therefore bounds the absolute Gram deviation by \(36\varepsilon_i+4\sqrt3\sqrt{\varepsilon_i}\le8\sqrt{\varepsilon_i}\), using \(\varepsilon_i<3/(16m)=1/1296\). Taking the supremum over unit \(H\) bounds the operator norm. The [balanced moment identity](balanced-partial-transpose-coupling.md) gives \(v_j-1/6=\|G_j-I_8/4\|_{\rm HS}^2/9\), so the resulting outer fourth bound has coefficient \(8\cdot 8^2/9\). These implications apply to arbitrary AME candidates.

## A bound without rank rounding

For all \(\varepsilon_i\ge0\), without the small-moment hypothesis, the exact quadratic form (2) yields
\[
 0\le v_j-\tfrac16\le \tfrac{448}{3}\varepsilon_i
 \qquad (j\in D).
\]
This uses the negative part of \(R\) directly. Write \(R=R_+-R_-\) with \(R_\pm\succeq0\). The spectral formula for the cubic moment gives
\[
 \varepsilon_i=\tfrac{27}{8}\tau_{3m}[R^2(I-R)].
\]
Indeed \(Z=(I-3R)/2\) and the positive polynomial \((1+z)(z-1/2)^2\) becomes \((27/8)r^2(1-r)\) on an eigenvalue \(r\) of \(R\). The eigenvalues of \(R\) are at most one. On its negative spectrum \(r^2(1-r)\ge r^2\), so \(\|R_-\|_F^2\le 8m\varepsilon_i/9\). Also \(\|R_+\|_F^2\le\operatorname{Tr}R^2=m/3\).

The two same-sign terms in \(\operatorname{Tr}(RH'_jRH'_j)\) are nonnegative, since for \(A\succeq0\), \(\operatorname{Tr}(AH'_jAH'_j)=\|A^{1/2}H'_jA^{1/2}\|_F^2\). The two cross terms agree by cyclicity and each is bounded above by \(2\|R_+\|_F\|R_-\|_F\), using Cauchy–Schwarz and \(\|H'\|_\infty^2\le2\). Equation (2) therefore gives
\[
 \widetilde G_j-I_8/4\succeq -2\sqrt{6\varepsilon_i}\,I_8.
\]
The deviation has trace zero. For any eight real eigenvalues \(x_a\ge-h\) summing to zero, the shifted numbers \(x_a+h\) are nonnegative and sum to \(8h\). Consequently \(\sum_a x_a^2=\sum_a(x_a+h)^2-8h^2\le56h^2\). Apply this with \(h=2\sqrt{6\varepsilon_i}\) and divide by nine in the outer fourth-moment identity. This proves the bound over the whole cubic range, while the rank-preserving argument gives the smaller coefficient when its hypothesis holds.
