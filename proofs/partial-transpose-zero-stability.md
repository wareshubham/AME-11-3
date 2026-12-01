# Stability of the zero cubic partial-transpose endpoint

Let \(\psi\) be pure on a balanced partition of dimensions \(3,m,m\), all three block marginals maximally mixed, with \(3\mid m\). Put \(P=m\rho_{iJ}\), \(Z=P^{\mathsf T_i}\), and \(\varepsilon=\tau_{3m}(Z^3)\), where \(\tau_{3m}\) is normalized trace. There is a vector \(\psi_0\) equivalent under block unitaries to the three-qutrit antisymmetric state tensored with a rank-\(m/3\) maximally entangled vector such that
\[
 \|\psi-\psi_0\|\le (2+2\sqrt3)(1+3\sqrt2)\sqrt{\varepsilon}.
\]
If \(\varepsilon<3/(16m)\), the constant improves to \(2+6\sqrt2\). This quantifies the [zero endpoint classification](partial-transpose-zero-endpoint.md) on any labeled \(1|5|5\) partition of a hypothetical AME(11,3), with \(m=243\).

## Rounding the partial transpose

The [partial-transpose cap](partial-transpose-cut-moments.md) gives \(-I\preceq Z\preceq I\), and \(\tau_{3m}(Z)=\tau_{3m}(Z^2)=1/3\). Consequently \(\varepsilon=\tau_{3m}[(I+Z)(Z-I/2)^2]\). For \(z\in[-1,1]\), let \(d(z)\) be its distance to \(\{-1,1/2\}\). Then
\[
 (1+z)(z-1/2)^2\ge\tfrac34 d(z)^2.
\]
For \(z\le-1/4\), the nearer endpoint is \(-1\), and \((z-1/2)^2/(z+1)\ge3/4\) where the denominator is nonzero, since the numerator is at least \(9/16\) and the denominator at most \(3/4\). For \(z\ge-1/4\), use \(1+z\ge3/4\). The endpoint itself satisfies the inequality.

Round \(Z\) spectrally to the nearer endpoint, obtaining \(Z_0\) with \(\|Z-Z_0\|_F^2\le4m\varepsilon\), where \(F\) denotes the unnormalized Frobenius norm. Set \(R=(I-2Z)/3\) and \(Q=(I-2Z_0)/3\). The operator \(Q\) is a projection and
\[
 b:=\|Q-R\|_F\le\tfrac43\sqrt{m\varepsilon}.
\]
To control the rank, put \(g(z)=(4/9)(z-1/2)^2\) and \(f(z)=(1+z)(z-1/2)^2\). The first two moments give \(\tau_{3m}(g(Z))=1/9\). The rounding indicator satisfies
\[
 |\mathbf 1_{z\le-1/4}-g(z)|\le \tfrac{16}{9} f(z).
\]
Above \(-1/4\) this follows from \(1+z\ge3/4\). Below it, use \(1-g(z)=(4/9)(1+z)(2-z)\) and \(2-z\le4(z-1/2)^2\), the latter equivalent to \((z-1)(4z+1)\ge0\). The same bound holds at the rounding tie for either choice. Thus \(|\operatorname{rank}Q-r|\le (16/3)m\varepsilon\), where \(r=m/3\). When \(\varepsilon<3/(16m)\), the rank already equals \(r\). Otherwise enlarge or shrink \(Q\) to a rank-\(r\) projection by adding or deleting orthogonal directions. This costs at most \(\sqrt{|\operatorname{rank}Q-r|}\) in Frobenius norm. Denote the corrected projection again by \(Q\), with
\[
 b:=\|Q-R\|_F\le (4/3+4/\sqrt3)\sqrt{m\varepsilon}.
\]
In the small-\(\varepsilon\) case, keep the original bound \(b\le(4/3)\sqrt{m\varepsilon}\). In either case \(\operatorname{Tr}_i R=I_J/3\).

## Rounding the range to a maximally entangled factor

Choose orthonormal columns \(u_a=\sum_{j=0}^2 |j\rangle w_{ja}\) for the range of \(Q\). Form the square matrix \(W\) with columns \(\sqrt3\,w_{ja}\), indexed by \((j,a)\). Because \(\operatorname{Tr}_i R=I_J/3\), its Gram on the output space satisfies
\[
 \|WW^\dagger-I_J\|_F=3\|\operatorname{Tr}_i(Q-R)\|_F\le3\sqrt3\,b.
\]
The partial trace bound is Cauchy–Schwarz on the three diagonal blocks. Replace the singular values of \(W\) by one to get a unitary \(W_0\). The scalar inequality \(|s-1|\le |s^2-1|\) for \(s\ge0\) gives \(\|W-W_0\|_F\le3\sqrt3\,b\).

Define \(u_a^0\) using the columns of \(W_0\) in place of those of \(W\), again dividing by \(\sqrt3\). These vectors are orthonormal and \(\sum_a\|u_a-u_a^0\|^2\le9b^2\). Their range projection \(Q_0\) satisfies \(\|Q-Q_0\|_F\le3\sqrt2\,b\), since for equal ranks this squared distance equals twice \(\sum_a\|(I-Q_0)u_a\|^2\). The unitary \(W_0\) puts \(Q_0\) into the Bell-projection form of the exact endpoint classification. Thus \(P_0=(I-3Q_0^{\mathsf T_i})/2\) is a rank-\(m\) antisymmetric-factor projector and
\[
 \|P-P_0\|_F
 =\tfrac32\|R-Q_0\|_F
 \le \tfrac32(1+3\sqrt2)b.
\]

Both \(P/m\) and \(P_0/m\) have flat Schmidt spectra. In principal-vector bases for their ranges, align the corresponding purifying basis on \(K\). If the principal cosines are \(s_j\in[0,1]\), the resulting purification \(\psi_0\) has squared distance \((2/m)\sum_j(1-s_j)\) from \(\psi\). This is at most \((2/m)\sum_j(1-s_j^2)=\|P-P_0\|_F^2/m\). Substituting the bounds on \(b\) gives both stated constants. The classification of \(P_0\) gives the claimed form of \(\psi_0\).

The estimate treats each partition separately. It supplies explicit error control for comparing the near-antisymmetric factorizations of overlapping partitions.
