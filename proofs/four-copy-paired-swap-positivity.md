# Four-copy positivity with paired swaps

The [four-copy contraction equations](four-copy-contraction-equations.md) constrain real permutation moments. The same moments determine probabilities for a joint measurement of the local \(S_4\) irrep label and the swaps of copies \(1,2\) and \(3,4\). The probabilities satisfy exact marginal equations and upper bounds from the global copy symmetry. These conditions apply to every hypothetical pure AME(11,3) state.

## Nine local outcomes

Write \(\lambda\) for the local irrep partition and \(h=(h_1,h_2)\) for the two swap signs. The swaps commute and belong to \(S_4\), so both commute with its central irrep projectors. For \(V=(\mathbb C^3)^{\otimes4}\), the multiplicity \(d_\lambda\) of each irrep and the allowed signs are

| \(\lambda\) | \(d_\lambda\) | Allowed \(h\) |
|---|---:|---|
| \((4)\) | 15 | \(++\) |
| \((3,1)\) | 15 | \(++,-+,+-\) |
| \((2,2)\) | 6 | \(++,--\) |
| \((2,1,1)\) | 3 | \(--,+-,-+\) |

Each displayed \(h\) has a one-dimensional eigenspace in the corresponding irrep. For \((3,1)\), use the real standard representation on the sum-zero subspace of \(\mathbb R^4\). Eigenvectors for \(++,-+,+-\) are \((1,1,-1,-1),(1,-1,0,0),(0,0,1,-1)\), respectively. The sign twist gives \((2,1,1)\), negating both signs. The irrep \((2,2)\) is the standard representation on the sum-zero subspace of the three pairings of four points. In the pairing order \(12|34,13|24,14|23\), each swap fixes the first pairing and exchanges the other two. Thus \((2,-1,-1)\) and \((0,1,-1)\) give \(++\) and \(--\). The remaining partition \((1,1,1,1)\) is absent by the local antisymmetrizer. The multiplicities in the table follow by taking the character inner product with \(g\mapsto 3^{\#\operatorname{cycles}(g)}\).

Let \(q_m\) be the probability that the nine outcomes occur with counts \(m=(m_{\lambda,h})\), after averaging over permutations of sites. For any at most five sites the four-copy marginal is maximally mixed. Each local outcome then has probability \(b_{\lambda,h}=d_\lambda/81\), independently. Thus for \(|t|=\sum_{\lambda,h}t_{\lambda,h}\le5\),
\[
\sum_m q_m\prod_{\lambda,h}\binom{m_{\lambda,h}}{t_{\lambda,h}}
=\frac{11!}{(11-|t|)!\prod_{\lambda,h}t_{\lambda,h}!}
\prod_{\lambda,h}b_{\lambda,h}^{t_{\lambda,h}}.
\]

There is a second exact marginal on all eleven sites. Put \(r_h=\sum_\lambda m_{\lambda,h}\). The fixed labeled swap-pattern probability at weight \(a\) is \(p_a\) from the [two-copy transform](two-copy-projectors.md). The two pairs of copies are independent in \(\psi^{\otimes4}\). Summing over irrep labels gives
\[
\sum_{m:\,\sum_\lambda m_{\lambda,h}=r_h\ \forall h}q_m
=\frac{11!}{\prod_h r_h!}\,
p_{r_{-+}+r_{--}}\,p_{r_{+-}+r_{--}} .
\]

## Global copy-symmetry bound

Let \(c_\lambda=\sum_h m_{\lambda,h}\) and \(u_c=\sum_{m:\,c(m)=c}q_m\). For each local outcome choose the real eigenvector \(v_{\lambda,h}\) above, taking \(v=1\) for the trivial irrep. With \(D_\lambda\) the corresponding representation, define
\[
a_{\lambda,h}(g)=
\frac{v_{\lambda,h}^{\mathsf T}D_\lambda(g)v_{\lambda,h}}
     {v_{\lambda,h}^{\mathsf T}v_{\lambda,h}},
\qquad
w_m=\frac1{24}\sum_{g\in S_4}\prod_{\lambda,h}
 a_{\lambda,h}(g)^{m_{\lambda,h}}.
\]
All the entries in this calculation are rational. Terms with zero exponent contribute one.

Fix a word of irrep labels \((\lambda_i)\). Its subnormalized state on the irrep factors lies in the diagonal \(S_4\)-invariant subspace, since \(\psi^{\otimes4}\) is fixed by the common copy action. Let \(\Pi\) be the projector onto that subspace and \(v\) the tensor product of the normalized local eigenvectors for a specified word of signs. The projector \(|v\rangle\langle v|\), compressed by \(\Pi\), has largest eigenvalue \(\|\Pi v\|^2=w_m\). Hence the probability of the specified joint word is at most \(w_m\) times the probability of its irrep word. By site averaging, the labeled probabilities within a fixed count pattern agree. The number of joint words divided by the number of irrep words is \(\prod_\lambda c_\lambda!/\prod_{\lambda,h}m_{\lambda,h}!\). Therefore
\[
0\le q_m\le
w_m\,\frac{\prod_\lambda c_\lambda!}{\prod_{\lambda,h}m_{\lambda,h}!}\,u_c.
\]
In particular \(w_m=0\) forbids that joint outcome count. The inequalities and marginal equations form a rational linear feasibility test. Its probabilities are linear combinations of the same four-copy permutation moments, since both the local irrep projectors and swap projectors are in the group algebra. Thus a test can also impose these conditions jointly with the contraction equations.
