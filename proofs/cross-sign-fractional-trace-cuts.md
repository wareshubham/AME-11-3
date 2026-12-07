# Fractional-trace cuts for the cross-sign completion

The explicit [archived completion](cross-sign-degree-inequalities.md) passes its degree equations and the Gram and purity tests for all nonnegative mixtures. It cannot arise from a physical four-copy state. A new linear inequality detects this using the integer ranks of the conditioned support projectors.

Fix the \(6|5\) split, an outside sign word \(B\), and a set \(\mathcal A\) of retained sign words in its compatible parity class. Let \(q=3^{-10}\). The [flat-Schmidt identity](four-copy-cross-sign-coherence.md) gives \(R_B=q Q_B\) with \(Q_B\) an orthogonal projection. Let \(P=\sum_{\alpha\in\mathcal A}P_\alpha\) and
\[
 t=\operatorname{Tr}(P Q_B)=q^{-1}\sum_{\alpha\in\mathcal A}p(B,\alpha),
 \qquad f=t-\lfloor t\rfloor .
\]
Then
\[
 \sum_{\alpha\in\mathcal A,\ \beta\notin\mathcal A}
 W^{BB}_{\alpha\beta}\ \ge\ q^2 f(1-f).
 \tag{1}
\]
Indeed the sum on the left is \(q^2\|(I-P)Q_BP\|_F^2=q^2\bigl(\operatorname{Tr}Y-\operatorname{Tr}Y^2\bigr)\), with \(Y=P Q_B P\). The eigenvalues of \(Y\) lie in \([0,1]\) and have sum \(t\). Their squared sum is at most \(\lfloor t\rfloor+f^2\), by transferring mass to endpoints when two eigenvalues are strictly between zero and one. This proves (1). In particular, zero coherence across a cut of retained words forces its trace to be integral.

When \(\mathcal A\) is a union of weight layers \(I\), the right-hand side is constant over site relabelings and weight-layer averaging. For \(n_i=\binom6i\), the inequality in the completion variables is
\[
 \sum_{i\in I,\ j\notin I} n_i n_j (X_{ij})_{BB}
 \ \ge\ q^2 f(1-f),
 \qquad
 t=q^{-1}\sum_{i\in I} n_i p_{i+|B|}.
\]
The sum ranges over compatible parity layers. All coefficients are exact rationals determined by the fixed [two-copy sign probabilities](two-copy-projectors.md).

## Exact failure of the archived completion

Choose an outside word of weight one and \(I=\{1\}\). Then \(p_2=363/62208\) and
\[
 t=3^{10}\cdot6\,p_2=\frac{264627}{128},\qquad
 f=\frac{51}{128}.
\]
The required right-hand side is \(1309/19042491875328>0\). The explicit completion uses only same-layer edges in odd parity, so its left-hand side is zero. Thus this completion cannot realize the required coherent overlaps. The diagonal law might admit a different completion.

The argument also gives additional linear inequalities for indicator mixtures of outside words. For a set \(\mathcal B\) of outside words of the same parity, \(\sum_{B\in\mathcal B}Q_B\) is again an orthogonal projection. Replace \(t\) by the sum of the corresponding traces and replace the left-hand side by the same retained cut applied to the outside quadratic form with \(z=\mathbf1_{\mathcal B}\). The proof applies unchanged to the compressed sum of support projections. Feasibility of the free-law completion with these fractional-trace cuts remains open.

The same cuts can select only part of a weight layer. Write \(k_i\) for the number of selected words of weight \(i\), with \(0\le k_i\le n_i\). Average over all choices with these counts. The trace \(t=q^{-1}\sum_i k_i p_{i+|B|}\) is constant, and the coefficient of \((X_{ii})_{BB}\) on the left is \(k_i(n_i-k_i)\). For \(i<j\) the coefficient of \((X_{ij})_{BB}\) is \(k_i(n_j-k_j)+k_j(n_i-k_i)\). These are the counts of retained edges with exactly one selected endpoint. Thus no word-level edge variables are needed. The same counts apply with \((X_{ij})_{BB}\) replaced by the indicator-mixture quadratic form. Complementary retained selections give identical inequalities, since the total trace of the projection is an integer.
