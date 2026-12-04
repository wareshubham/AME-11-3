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

## Using the purity of the compressed cubic tensor

The linear coefficient in (1) can be improved:
\[
 \operatorname{Var}_{x}[\bar d(x)]\le \frac1{588}-\frac{s}{2450}.
 \tag{2}
\]
The additional information is that \(N\) comes from a single symmetric vector. Because \(N\preceq M\) and \(\operatorname{Tr}_2 M=I_3\), its one-site marginal is at most \(I_3\). Its two-site marginal \(N\) has the same nonzero eigenvalues as the complementary one-site marginal of \(|f\rangle\langle f|\), by Schmidt decomposition. Symmetry makes this one-site marginal equal to \(\operatorname{Tr}_2N\), up to the labeling of the copies. Consequently \(N\preceq I\).

Put \(Q=M-N\succeq0\), of trace \(3-s\), and let \(\lambda=\lambda_{\max}(M)\). Then
\[
 \lambda\le 4-s,\qquad
 \operatorname{Tr}(M^2)
 \le s+2(3-s)+(3-s)^2=15-7s+s^2 .
\]
The second bound expands \(\operatorname{Tr}(N+Q)^2\) and uses \(N\preceq I\) and \(\operatorname{Tr}Q^2\le(\operatorname{Tr}Q)^2\). It is useful at large \(s\); at \(s=3\), it gives \(\operatorname{Tr}M^2\le3\).

Write \(D=9-\operatorname{Tr}(M^2)\). We show \(D\ge(9/5)s\).

- If \(\lambda\le2\) and \(s\le2\), the eigenvalue sum is three and every eigenvalue is at most two. The largest possible sum of squares is \(2^2+1^2=5\): transferring mass from a smaller positive eigenvalue to a larger one increases the squared sum until one reaches a bound. Hence \(D\ge4\ge2s\). For \(2\le s\le3\), the preceding bound gives \(D\ge2s\) since \((s-2)(s-3)\le0\).
- If \(2\le\lambda\le19/8\), the eigenvalues other than \(\lambda\) sum to \(3-\lambda\), so \(D\ge2\lambda(3-\lambda)\). On this interval \(2\lambda(3-\lambda)\ge(9/5)(4-\lambda)\), since the difference is concave and positive at both endpoints. The bound \(s\le4-\lambda\) finishes this case.
- If \(19/8\le\lambda\le3\), the symmetric projection estimate in the first part gives \(s\le3\lambda(3-\lambda)/(2(\lambda-1))\). Combined with \(D\ge2\lambda(3-\lambda)\), it gives \(D\ge(4/3)(\lambda-1)s\ge(11/6)s\).

Substituting \(D\ge(9/5)s\) into the exact variance formula proves (2), since \(4410\cdot5/9=2450\). This is still a linear inequality in the three- and four-copy statistics. The quadratic bound on \(\operatorname{Tr}(M^2)\) can be kept as an additional constraint when \(s\) is large.

## Archived three-copy replay

The positive contraction also gives \(0\le s\le3\) from \(N\preceq M\). This upper bound can be audited against the archived [factorized PPT certificate](../certificates/three_copy_factorized_ppt_extension.json). Register a single exact arithmetic replay at repository commit 59c8112, one process, no random seed, at most 30 seconds and 1 GiB address space. The inputs are that certificate and the signed-orbit ordering in the [three-copy SDP model](../experiments/three_copy_ppt_sdp.py).

The event in question has ten antisymmetric physical labels. The remaining reference label must be trivial: a charge label violates global cycle invariance, and a further antisymmetric label would give odd total parity. For the fixed reference this is diagonal count \((1,10,0,0,0,0)\), whose per-word weight is \(x/(4\cdot11)\) in the archived normalization. Apply the following to that count under the registered budget and record the exact result.

```python
import json
from fractions import Fraction
from pathlib import Path
from three_copy_ppt_sdp import signed_orbits

_, lookup = signed_orbits()
weight_index, sign = lookup[(1, 10, 0, 0, 0, 0)]
data = json.loads(Path("certificates/three_copy_factorized_ppt_extension.json").read_text())
p = sign * Fraction(data["weights"][weight_index]) / 44
s = 6912 * 3**13 * p
print("p =", p, "; s =", s, "; exceeds three:", s > 3)
```

The exact replay gives \(p_3=1256119/5790786156342337500\) and \(s=58605488064/24516868009375\), approximately \(0.002390415\). The signed lookup and direct indexing of the ordered representatives both gave the same weight at index 71. Thus the archived three-copy point passes \(s\le3\). Any four-copy law that can be paired with this particular three-copy point and satisfies (2) must have mean conditional variance at most approximately \(0.001699704593\), with the exact bound given by \(1/588-s/2450\). This replay does not impose that value of \(s\) on other points of the three-copy relaxation.
