# Integer count constraints on six-copy cross-sign moments

The [fractional-trace cuts](cross-sign-fractional-trace-cuts.md) bound a four-copy variance. The same integer count gives additional inequalities involving a six-copy moment. For a fixed outside word \(B\), let \(Q=3^{10}R_B\) be its support projection from the [flat-Schmidt identity](four-copy-cross-sign-coherence.md), and let \(P\) be a sum of retained sign projectors. The same argument works when \(Q\) is a sum of compatible outside support projections. Write
\[
 h=\operatorname{rank}Q,\qquad t=\operatorname{Tr}(PQ),\qquad
 u=\operatorname{Tr}[(PQP)^2],\qquad v=\operatorname{Tr}[(PQP)^3].
\]
The rank \(h\) and trace \(t\) are fixed for a given choice, from the sector dimensions and labeled [two-copy probabilities](two-copy-projectors.md).

## An integer-valued count

Let \(V\) have orthonormal columns spanning the range of \(Q\) and choose a basis where \(P\) is diagonal. Draw \(h\) distinct basis indices \(J\) with probability \(|\det V_J|^2\), where \(V_J\) selects those rows. Cauchy–Binet gives normalization. Let \(N\) count how many drawn indices are in the range of \(P\). Applying Cauchy–Binet with diagonal weights \(z\) on that range gives
\[
 \mathbb E[z^N]=\det[I+(z-1)V^\dagger P V].
\]
In particular \(N\) has the law of a sum of independent Bernoulli variables with parameters the eigenvalues of \(V^\dagger P V\). The generating function or its first three derivatives gives raw moments
\[
 \mathbb E N=t,\qquad
 e_2:=\mathbb E N^2=t^2+t-u,\qquad
 e_3:=\mathbb E N^3=t^3+3t(t-u)+t-3u+2v.
\]
The support lies in \([\ell,b]\cap\mathbb Z\), with \(\ell=\max(0,h-\operatorname{rank}(I-P))\) and \(b=\min(h,\operatorname{rank}P)\).

For each integer \(j\), both \((N-j)(N-j-1)(N-\ell)\) and \((N-j)(N-j-1)(b-N)\) are nonnegative. Their expectations give
\[
\begin{aligned}
 e_3-(2j+1+\ell)e_2+[j(j+1)+\ell(2j+1)]t-\ell j(j+1)&\ge0,\\
 -e_3+(b+2j+1)e_2-[j(j+1)+b(2j+1)]t+bj(j+1)&\ge0.
\end{aligned}
\]
These are linear rows in \(u,v\) because \(t\) is fixed. The lower-order polynomial \((N-j)(N-j-1)\) recovers the fractional-trace inequality by taking \(j=\lfloor t\rfloor\).

## Copy interpretation

The \(u\) observable uses the exchange of two copy pairs on the retained sites, with the corresponding sign projectors on each pair. For \(v\), use a cycle of three pairs on the retained sites. Tracing three copies of \(P R_B P\) against that cycle gives \(\operatorname{Tr}[(P R_B P)^3]\); multiply by \(3^{30}\) to obtain \(v\). On the outside sites, each pair has the same specified word \(B\). With a union of outside words, sum the projector on each pair independently over that union. These are four- and six-copy permutation expectations. The inequalities can be averaged over labeled cuts with the same fixed counts. No feasibility test of these six-copy rows is claimed here.

The integer support adds information beyond scalar positivity of the eigenvalue moments. For example, the abstract parameters \(h=2,\ t=1,\ u=3/5,\ v=19/50\) pass the scalar tests \(u^2\le tv\) and \((t-u)^2\le(h-t)(u-v)\), and pass the fractional variance bound. But if \(\ell=0,b=2\), the polynomial \(N(N-1)(N-2)\) vanishes identically. It forces \(v=2/5\) at these \(t,u\), so the integer test rejects the example.
