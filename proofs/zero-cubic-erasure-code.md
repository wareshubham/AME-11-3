# A six-qutrit erasure code from a zero cubic endpoint

Let \(D\) be a six-site set of a hypothetical AME(11,3) state, \(P=243\rho_D\), and \(U=I-2P\). For \(j\in D\), write \(Z_j=P^{\mathsf T_j}\) and \(\varepsilon_j=\tau_{729}(Z_j^3)\). These are the normalized small-cut cubic moments for the partitions with singled-out site \(j\) and outer blocks \(D\setminus\{j\}\), \(D^c\).

If \(\varepsilon_i=0\) for some \(i\in D\), then \(\sigma=U^{\mathsf T_i}/243\) is the normalized projector of an 81-dimensional code on six qutrits that corrects erasure of any one of its sites. Its five-site marginals are all maximally mixed. For each \(j\ne i\), the negativity \(N_{ij}\) of \(\sigma\) across \(\{i,j\}|D\setminus\{i,j\}\) satisfies
\[
 \frac{N_{ij}^2}{24}\le\varepsilon_j\le\frac23 N_{ij}.
\]
In particular the neighboring cubic moment is zero exactly when this two-versus-four cut of the same code projector has positive partial transpose.

## The erasure code

The [zero endpoint classification](partial-transpose-zero-endpoint.md) gives \(U^{\mathsf T_i}=3R\) for an orthogonal projection \(R\) of rank 81. For every \(j\in D\), the original five-site marginal gives \(\operatorname{Tr}_j U=I_{D\setminus\{j\}}\). Taking the transpose on \(i\) preserves this identity, including when \(i\) itself is traced out. Hence \(\operatorname{Tr}_j R=I/3\) for every \(j\) and \(\sigma=R/81\).

Fix one erased site \(j\). Expand an orthonormal code basis as \(u_a=\sum_{b=0}^2|b\rangle_j w_{ba}\), with \(1\le a\le81\). The 243 columns \(\sqrt3\,w_{ba}\) form a square unitary by \(\operatorname{Tr}_j R=I/3\). Its inverse on the remaining sites puts every encoded vector into the form \(|\Omega_3\rangle\otimes|\xi\rangle\), with the Bell factor shared with \(j\) and \(\xi\) the original 81-dimensional input on the remaining sites. After erasure, discarding the mixed Bell factor recovers \(\xi\) exactly. The argument works for every site.

## Coupling the neighboring cuts

Since partial transposes commute and square to identity, \(\sigma^{\mathsf T_{ij}}=(I-2Z_j)/243\). Negativity is the sum of absolute values of the negative eigenvalues of this operator, so
\[
 N_{ij}=6\tau_{729}\!\big[(Z_j-I/2)_+\big].
\]
The [spectral cap](partial-transpose-cut-moments.md) puts the eigenvalues \(z\) of \(Z_j\) in \([-1,1]\). Regard them as a random variable under normalized trace. The first and second moments both equal \(1/3\). Thus \(\mathbb E[(1+z)(z-1/2)]=0\) and \(\varepsilon_j=\mathbb E[(1+z)(z-1/2)^2]\).

On \(z>1/2\), the contribution to \(\varepsilon_j\) is at least \((3/2)\mathbb E[(z-1/2)_+^2]\), which is at least \((3/2)(N_{ij}/6)^2\) by Cauchy–Schwarz. For the upper bound, let \(M=\mathbb E[(1+z)(z-1/2)_+]\). The zero signed first moment implies \(M=\mathbb E[(1+z)(1/2-z)_+]\). On each side of \(1/2\), the absolute distance to it is at most \(1/2\) or \(3/2\), respectively. Consequently \(\varepsilon_j\le(1/2+3/2)M\le4\mathbb E[(z-1/2)_+]=2N_{ij}/3\). This connects the cubic endpoints on two different partitions of the hypothetical AME state through a single code projector.
