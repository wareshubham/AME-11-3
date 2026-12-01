# Approximate erasure recovery near the zero cubic endpoint

Fix a six-site set \(D\) of a hypothetical AME(11,3) state. Put \(m=243\), \(r=m/3\), \(P=m\rho_D\), and \(\varepsilon_i=\tau_{3m}[(P^{\mathsf T_i})^3]\). If \(\varepsilon_i<3/(16m)=1/1296\) for one site \(i\in D\), then there is a rank-\(81\) encoding on \(D\) for which every single-site erasure has a decoder with entanglement fidelity at least \(1-48\varepsilon_i\). The decoder may depend on the erased site. The encoding is the same for all six erasures.

This strengthens the [exact erasure-code statement](zero-cubic-erasure-code.md) to a quantitative form. It also couples the same approximate code to the cubic moments at the other five sites.

## Recovery of the same encoding after every erasure

Write \(R=(I-2P^{\mathsf T_i})/3\). The [spectral rounding bound](partial-transpose-zero-stability.md#rounding-the-partial-transpose) gives one rank-\(r\) projector \(Q\) with \(b=\|Q-R\|_F\le(4/3)\sqrt{m\varepsilon_i}\). For all \(j\in D\), the five-site marginal condition gives \(\operatorname{Tr}_j R=I/3\). Choose an orthonormal basis \(u_a\) of the range of \(Q\) once and let \(V|a\rangle=u_a\).

Fix an erased site \(j\). Expand \(u_a=\sum_{\ell=0}^2|\ell\rangle_j w_{\ell a}\). The square matrix \(W_j\) of columns \(\sqrt3\,w_{\ell a}\) satisfies
\[
 \|W_jW_j^\dagger-I\|_F
 =3\|\operatorname{Tr}_j(Q-R)\|_F\le 3\sqrt3\,b.
\]
Replacing its singular values by one gives a unitary \(W_{j,0}\) with \(\|W_j-W_{j,0}\|_F\le3\sqrt3\,b\), by \(|s-1|\le|s^2-1|\) for \(s\ge0\). The isometry \(V_j\) built from the new columns, with the same index \(a\), obeys \(\|V-V_j\|_F\le3b\). Applying \(W_{j,0}^\dagger\) on the five surviving sites of a vector encoded by \(V_j\) separates the mixed Bell partner of site \(j\) from the original logical input. Discarding that partner therefore decodes \(V_j\) perfectly after erasure of \(j\).

Apply this decoder to \(V\), using a rank-\(r\) normalized maximally entangled input with an untouched reference. The encoded pure vectors from \(V\) and \(V_j\) differ in norm by at most \(3b/\sqrt r\), since the squared distance is \(\|V-V_j\|_F^2/r\). Their squared overlap is at least \(1-9b^2/r\): for normalized vectors \(a,b'\), \(1-|\langle a,b'\rangle|^2\le\|a-b'\|^2\). Fidelity cannot decrease under tracing out site \(j\) and applying the decoder. Its output on \(V_j\) is the original maximally entangled input, so the entanglement fidelity for \(V\) is at least \(1-9b^2/r\ge1-48\varepsilon_i\). This is a separate guarantee for each of the six known erasure locations.

## Negativity on the overlapping two-versus-four cuts

Put \(\sigma=Q/r\) and, for \(j\ne i\), let \(N_{ij}\) be the negativity of \(\sigma\) after transposing \(i,j\). The trace-one Hermitian operator \(R^{\mathsf T_{ij}}/r\) equals \((I-2P^{\mathsf T_j})/m\). Let \(n_j\) be the sum of the magnitudes of its negative eigenvalues. Then
\[
 |N_{ij}-n_j|\le \frac12\|(\sigma-R/r)^{\mathsf T_{ij}}\|_1
 \le\frac{\sqrt{3m}}{2r} b
 \le 2\sqrt3\sqrt{\varepsilon_i}.
\]
The first inequality uses trace one on both sides and the reverse triangle inequality for trace norm. The second uses invariance of Frobenius norm under partial transpose. Since the proof of the [neighboring cubic bounds](zero-cubic-erasure-code.md#coupling-the-neighboring-cuts) uses only the spectrum of \(P^{\mathsf T_j}\) to bound \(n_j\), it gives \(n_j^2/24\le\varepsilon_j\le 2n_j/3\) here as well. In particular, all five neighboring cubic moments constrain pair-cut negativities of the same recoverable encoding, with the explicit additive error above.
