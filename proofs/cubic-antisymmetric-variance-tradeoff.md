# A three-copy bound on the four-copy mean purity variance

Fix a reference qutrit of a hypothetical AME(11,3) state. Let \(p_3\) be the three-copy probability of projecting onto the one-dimensional completely antisymmetric subspace at each of the other ten sites, leaving the reference unmeasured. Put \(s=6912\cdot3^{13}p_3\). Then the average \(\bar d(x)\) of the 252 five-site conditional purity defects satisfies the linear moment inequality
\[
 \operatorname{Var}_{x}[\bar d(x)]\le\frac1{588}-\frac{s}{4410}.
 \tag{1}
\]
The variance is for a Haar reference ray. This couples a four-copy statistic to a three-copy probability at the same reference, and the inequality survives reference averaging.

## Compressing the symmetric cubic tensor

Use the reference isometry \(V:\mathbb C^3\to(\mathbb C^3)^{\otimes10}\) of the [antisymmetric contraction](conditional-antisymmetric-map.md). Let \(B\) be the two-copy map obtained at each of the ten physical sites by contraction with \(\varepsilon_{pqr}/\sqrt2\) on the first two indices, with \(r\) as output, where \(\varepsilon\) is the qutrit Levi-Civita tensor. Thus \(B^\dagger B=T\), and \(M=6912T\) is the positive operator with support on \(\operatorname{Sym}^2\mathbb C^3\), trace three and one-copy partial traces \(I_3\), used in the [mean Gram bound](common-reference-mean-gram.md).

Contract the output of \(B\) with \(V^{\mathsf T}\), and write the resulting coefficients as \(F_{ab,c}\) with the first two indices the original inputs. This is a completely symmetric three-index tensor: transposing any two input copies changes sign in every local Levi-Civita tensor and the total sign on ten sites is positive. Let \(f\) be the symmetric three-qutrit vector with entries \(\sqrt{6912}\,\overline{F_{ab,c}}\). Then its two-copy marginal \(N=\operatorname{Tr}_3|f\rangle\langle f|\) satisfies \(0\preceq N\preceq M\), since \(V^{\mathsf T}\) is a contraction. Also \(\operatorname{Tr}N=\|f\|^2=s\). In fact the physical three-copy projection uses a local normalization of \(1/\sqrt6\) in place of \(1/\sqrt2\) at ten sites, contributing \(3^{-10}\) to the squared norm. The three reference flags contribute \(3^{-3}\). Thus \(p_3=3^{-13}\sum_{a,b,c}|F_{ab,c}|^2\), as claimed.

## A common spectral bound

Let \(\lambda\) be the largest eigenvalue of \(M\), with symmetric unit eigenvector \(u\). The marginal identity of \(M\) gives \(\lambda\operatorname{Tr}_2|u\rangle\langle u|\preceq I_3\). If \(P_{\mathrm{sym},3}\) is the symmetric three-copy projector, then
\[
 (\langle u|\otimes I)P_{\mathrm{sym},3}(|u\rangle\otimes I)
 =\frac{I+2\operatorname{Tr}_2|u\rangle\langle u|}{3}.
\]
Indeed the identity and the swap on the two slots of \(u\) act as identity in this compression. Each of the other four permutations compresses to the one-slot marginal of \(u\), using its symmetry. It follows that \(\langle u|N|u\rangle\le (1+2/\lambda)s/3\), since \(f\) is symmetric and the norm squared of its contraction against \(u\) is precisely that expectation.

By \(N\preceq M\), one also has \(s-\langle u|N|u\rangle\le3-\lambda\). For \(\lambda\ge2\), the preceding upper bound on \(\langle u|N|u\rangle\) makes the left side at least \(s/3\), so \(s\le3(3-\lambda)\). For \(\lambda<2\), the same inequality follows from \(s\le\operatorname{Tr}M=3\). Therefore \(\operatorname{Tr}(M^2)\le3\lambda\le9-s\).

Finally the mean Gram and covariance identities give \(\operatorname{Var}[\bar d]=(\operatorname{Tr}(M^2)-3/2)/4410\). Substitution proves (1). In particular a positive three-copy probability forces a strict improvement over the standalone upper variance bound. The bound applies to arbitrary pure AME candidates; whether it cuts the linked moment relaxation remains to be checked.
