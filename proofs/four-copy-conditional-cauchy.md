# Coupling successive conditional Haar moments

Let \(Y_j\) be the [postselection martingale](four-copy-conditional-moment.md), with fixed second moments \(v_j\). Write \(V=Y_{k-1}\), \(D=\mathbb E[Y_k^2\mid x_1,\ldots,x_{k-1}]-V^2\), and \(\Delta=v_k-v_{k-1}\). The one-qutrit identities give \(0\le D\le V^2/2\) and
\[
 \frac{11}{2}\mathbb E[V^2D]
 \le \mathbb EY_k^4-\mathbb EV^4
 \le \frac{44}{5}\mathbb E[V^2D].
\]

Suppose a previous fourth-moment bound is \(\mathbb EV^4\le U\). Set \(M=U-2v_{k-1}+1\), so \(\mathbb E[(V^2-1)^2]\le M\). With \(A=\mathbb E[V^2D]\), Cauchy–Schwarz and \(D^2\le V^2D/2\) give
\[
  (A-\Delta)^2
    =\bigl(\mathbb E[(V^2-1)D]\bigr)^2
    \le \mathbb E[(V^2-1)^2]\mathbb E[D^2]
    \le MA/2.
\]
Thus \(A\) lies in the interval
\[
  \Delta+\frac M4
   \ \pm\ \sqrt{\frac{M\Delta}{2}+\frac{M^2}{16}} .
\]
This holds for any chosen order of the postselection sites. Rounding the square root upward gives rational lower and upper increment bounds. Taking their intersection with the [existing increment bounds](four-copy-conditional-moment.md#consequences-for-four-copy-probabilities) maintains validity and improves the absolute upper bound used for the next step.

The [row generator](../experiments/four_copy_conditional_cauchy.py) starts from the exact six-site envelope and iterates through all larger postselections. Each increment is a known linear combination of the fully symmetric probabilities at two adjacent sizes. The derivation applies to every hypothetical pure AME(11,3) state.

## Directions using the actual previous moment

The same calculation also applies with \(M=\mathbb EV^4-2v_{k-1}+1\) left as a variable. It gives the necessary positive-semidefinite matrix
\[
\begin{pmatrix}M&A-\Delta\\ A-\Delta&A/2\end{pmatrix}.
\]
Write \(L=\mathbb EY_k^4-\mathbb EV^4\), \(\ell=11/2\), and \(h=44/5\). Testing the direction \((t,1)\) requires \(t^2 M+(2t+1/2)A-2t\Delta\ge0\). Since \(L/h\le A\le L/\ell\), replacing \(A\) by \(L/\ell\) for \(2t+1/2>0\), or by \(L/h\) for \(2t+1/2<0\), gives a necessary linear inequality on the two fourth moments. A rational direction with negative form after that replacement separates the candidate even after eliminating \(A\). The supplementary checker takes \(t=-(A_{\rm end}-\Delta)/M\) when \(M>0\), where \(A_{\rm end}\) is the corresponding endpoint of \([L/h,L/\ell]\). It evaluates every proposed separator in exact arithmetic.
