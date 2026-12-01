# Fourth-moment bounds from one qutrit at a time

For a hypothetical AME(11,3) state, the [postselection martingale](four-copy-postselection-positivity.md#scalar-fourth-moment-bounds) is \(Y_k=3^k\|(\langle x_1,\ldots,x_k|\otimes I)\psi\|^2\), with independent Haar qutrits \(x_i\). Its exact second moments are \(v_k=\mathbb E Y_k^2\). The distribution of a single Haar qutrit gives stronger fourth-moment inequalities than the scalar support bound.

## A trace-one qutrit density matrix

For a qutrit density matrix \(\sigma\), put \(W=3\langle x|\sigma|x\rangle=1+u\), \(H=3\sigma-I\), and \(h_j=\operatorname{Tr}H^j\). Then \(h_1=0\) and \(h_4=h_2^2/2\) by the cubic characteristic polynomial. The symmetric-projector Haar identity gives
\[
\mathbb E u=0,\qquad
\mathbb E u^2=h_2/12,\qquad
\mathbb E u^3=h_3/30,\qquad
\mathbb E u^4=h_2^2/60.
\]
Indeed the nonzero contributions to the third moment are the two three-cycles. For the fourth moment the three pairs of transpositions contribute \(3h_2^2\) and the six four-cycles contribute \(6h_4\), with denominator \(3\cdot4\cdot5\cdot6\).

For \(h_2>0\), expansion then gives
\[
 \frac{\mathbb E W^4-1}{\mathbb E W^2-1}
 =6+\frac85\frac{h_3}{h_2}+\frac{h_2}{5}.
\]
The eigenvalues of \(H\) lie in \([-1,2]\) and sum to zero. If \(h_3>0\), write them as \(a,-b,-c\), where \(a=b+c\le2\). Then \(h_3=3abc\), and \(h_3/h_2\le a/2\le1\) because \(a^2+b^2+c^2\ge6bc\). This upper bound also holds when \(h_3\le0\). Since \(h_2=9\operatorname{Tr}\sigma^2-3\le6\), the displayed ratio is at most \(44/5\).

If \(h_3<0\), write the eigenvalues as \(-a,b,c\), with \(a=b+c\le1\). The same calculation gives \(h_3/h_2\ge-a/2\) and \(h_2\ge3a^2/2\). The ratio is at least \(6-4a/5+3a^2/10\ge11/2\). When \(h_3\ge0\) it is at least six. Therefore
\[
 \frac{11}{2}(\mathbb E W^2-1)
 \ \le\ \mathbb E W^4-1\
 \le\ \frac{44}{5}(\mathbb E W^2-1).
\]
The uniform rank-two density matrix attains the lower coefficient, and a pure density matrix attains the upper one. The inequalities also hold when \(\sigma=I/3\), where both sides vanish.

## Consequences for four-copy probabilities

Condition on the first \(k-1\) Haar rays. On an outcome with \(Y_{k-1}>0\), the next step is \(Y_k=Y_{k-1}W\), where \(\sigma\) is the conditional next-site marginal. On zero outcomes \(Y_k\) is also zero. Let \(D=\mathbb E[Y_k^2\mid x_1,\ldots,x_{k-1}]-Y_{k-1}^2\). The conditional fourth-moment increment is bounded below by \(11Y_{k-1}^2D/2\) and above by \(44Y_{k-1}^2D/5\). Also \(0\le D\le Y_{k-1}^2/2\), since \(h_2\le6\).

For \(k=6\), \(Y_5=1\) exactly by the AME marginal. The swap transform gives \(v_6=1+1/2048\), so
\[
 1+\frac{11}{4096}\ \le\ \mathbb E Y_6^4\ \le\ 1+\frac{11}{2560}.
\]
For \(k>6\), using \(\mathbb E D=v_k-v_{k-1}\), \(Y_{k-1}^2D\ge2D^2\), and the previous pointwise cap \(Y_{k-1}\le B_{k-1}\) gives
\[
 11(v_k-v_{k-1})^2
 \le \mathbb E Y_k^4-\mathbb E Y_{k-1}^4
 \le \frac{44}{5}B_{k-1}^2(v_k-v_{k-1}).
\]
Here \(B_j=3^j\min(3^{-\min(j,11-j)},3^{11-j}/729)\). Substituting \(\mathbb E Y_j^4=(81/15)^j F_j\) gives rational linear inequalities on the same aggregate probabilities. [Row generator](../experiments/four_copy_conditional_moment.py)

## Tensor-product improvement at six sites

Put \(Z=Y_6-1\) and \(\delta=\mathbb E Z^2=1/2048\). The function \(Z\) is linear in the rank-one projector of each ray separately. Its conditional mean over any one ray is zero, because the other five sites have maximally mixed joint reduction. Thus \(Z\) lies in the sixth tensor power of the real space of traceless linear functions of a Haar qutrit projector.

On that one-site space the preceding moment identity gives \(\mathbb E f^4=C(\mathbb E f^2)^2\) with \(C=12/5\). For any real \(F\) in its \(k\)-fold tensor power, expanding the first variable in an orthonormal basis gives \(\mathbb E_1 F^2=\sum_i g_i^2\), with each \(g_i\) in the \((k-1)\)-fold tensor power. The triangle inequality in \(L^2\) gives \(\|\sum_i g_i^2\|_2\le\sum_i\|g_i^2\|_2\). Induction then yields \(\mathbb E F^4\le C^k(\mathbb E F^2)^2\).

The same three-eigenvalue argument gives \(|h_3|\le h_2^{3/2}/\sqrt6\) for any traceless Hermitian qutrit matrix. Hence \(|\mathbb E f^3|\le\kappa(\mathbb E f^2)^{3/2}\), with \(\kappa=2\sqrt2/5\). For the tensor product, apply this bound to the first variable, then the triangle inequality in \(L^{3/2}\) to \(\sum_i g_i^2\). Using \(\mathbb E|g_i|^3\le\sqrt{\mathbb E g_i^2\,\mathbb E g_i^4}\) gives \(|\mathbb E F^3|\le \kappa C^{(k-1)/2}(\mathbb E F^2)^{3/2}\).

It follows that \(\delta^2\le\mathbb E Z^4\le C^6\delta^2\) and \(|\mathbb E Z^3|\le\kappa C^{5/2}\delta^{3/2}\). Inserting these in \(1+6\delta+4\mathbb E Z^3+\mathbb E Z^4\) tightens both six-site bounds. The row generator rounds the cubic bound upward on a rational grid. It intersects the resulting interval with the single-qutrit interval.

The resulting interval used in the audit is
\[
\frac{8214217276773}{8192000000000}
\ \le\ \mathbb E Y_6^4\
\ \le\ \frac{501596553}{500000000}.
\]
The [exact control](../experiments/verify_four_copy_conditional_moment.py) checks the sharp one-site constants by direct integration and checks every generated row on the known four-qutrit AME state.
