# One cubic endpoint fixes six neighboring Fourier energies

For a six-site set \(D\) of a hypothetical AME(11,3), let \(P=m\rho_D\), where \(m=243\). For each \(j\in D\), use the partition \(j,D\setminus\{j\},D^c\). Write \(G_j\) for the traceless Choi Gram of that partition and \(v_j=\tau_{m^2}[(m\rho_{j^c}^{\mathsf T_{D^c}})^4]\) for its outer fourth moment, where \(\rho_{j^c}\) is the ten-site marginal. If the normalized cubic partial-transpose moment at one site \(i\in D\) is zero, then
\[
 G_j=\tfrac14 I_8,\qquad v_j=\tfrac16\qquad\text{for every }j\in D.
\]
In particular all six neighboring projector pairs at \(D\) are noncommuting. If instead the cubic moment \(\varepsilon_i=\tau_{3m}[(P^{\mathsf T_i})^3]\) is below \(3/(16m)\), then
\[
 0\le v_j-\tfrac16\le \tfrac{12800}{9}\,\varepsilon_i\qquad\text{for every }j\in D.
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

For the near-zero case, the [erasure rounding argument](near-zero-cubic-erasure-recovery.md) constructs, for each \(j\), a rank-\(m/3\) projection \(Q_{j,0}\) that exactly corrects erasure at \(j\) and satisfies \(\|R-Q_{j,0}\|_F\le(1+3\sqrt2)(4/3)\sqrt{m\varepsilon_i}\). The residual projector norm bound follows from the polar-aligned encoding isometries, using that the squared difference of two equal-rank projections is at most twice the squared difference of their isometries. The comparison projection \(Q_{j,0}\) has the same single-site norm identity at \(j\) as \(R\) did at the exact endpoint.

Normalize \(H\) by \(\tau_3(H^2)=1\). Its traceless spectrum gives \(\|H\|_\infty\le\sqrt2\), since the other two eigenvalues sum to minus any given eigenvalue. Let \(a=\|[P,H_j]\|_{2,\tau_{3m}}\). Comparing with \(Q_{j,0}\), using the same commutator transpose rule and \(\|[B,H_j]\|_F\le 2\|H\|_\infty\|B\|_F\), gives
\[
 |a-1/\sqrt2|\le 4\sqrt{2/3}(1+3\sqrt2)\sqrt{\varepsilon_i}.
\]
By (1) and positivity of the Gram, \(a\le\sqrt{2/3}\). Consequently
\[
 \left|\langle H,(\widetilde G_j-I_8/4)H\rangle_{\tau_3}\right|
 \le \tfrac32(\sqrt{2/3}+1/\sqrt2)\,4\sqrt{2/3}(1+3\sqrt2)\sqrt{\varepsilon_i}
 \le40\sqrt{\varepsilon_i}.
\]
Taking the supremum over unit \(H\) bounds the operator norm of the Gram deviation. The relation \(v_j-1/6=\|G_j-I_8/4\|_{\rm HS}^2/9\) from the [balanced moment coupling](balanced-partial-transpose-coupling.md) then gives the claimed factor \(8\cdot 40^2/9\). These implications hold for arbitrary candidates, without imposing any stabilizer or encoding model on the eleven-qutrit state.
