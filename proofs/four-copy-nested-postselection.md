# Four-copy mixed differences across postselection sets

The [shared-postselection covariance test](four-copy-postselection-positivity.md) compares a conditional paired-swap matrix with the unconditional matrix. Independence of the local Haar draws also couples these matrices across all postselection sizes. The coupling gives positive semidefinite mixed differences on the same nine-outcome count law.

Fix a set \(S\) of \(k\) sites. For \(T\subseteq S\), draw product Haar unit vectors only on \(T\), and let \(r_{T,A}\) be the unnormalized two-copy swap probability after this postselection. The antisymmetric set \(A\) is always a subset of \(S^c\). Thus every site of \(S\setminus T\) is assigned the symmetric swap outcome in \(r_{T,A}\). Write \(Z_T=(6^{|T|}r_{T,A})_{A\subseteq S^c}\) for the vector of rescaled probabilities.

If \(U\subseteq T\subseteq S\), then
\[
\mathbb E[Z_T\mid x_U]=Z_U.
\]
Indeed, averaging a new local two-copy projector \((|x_i\rangle\langle x_i|)^{\otimes 2}\) gives the symmetric projector divided by six. This inserts exactly the prescribed symmetric swap outcome at that site on the \(U\)-side. The normalization \(6^{|T|}\) cancels the denominators at the integrated sites. The equality holds for every fixed \(x_U\).

Denote the four-copy matrix from postselecting on \(T\) by \(M(T)\). In this proof, restrict its rows and columns to subsets of \(S^c\). Then
\[
E_T:=\mathbb E[Z_T Z_T^{\mathsf T}]
= (12/5)^{|T|} M(T)|_{S^c}.
\]
Here \(M(\varnothing)=pp^{\mathsf T}\), the outer product of the fixed labeled two-copy swap probabilities. For example, \(E_T-E_U\succeq0\) when \(U\subseteq T\), by the conditional expectation identity above.

There is a stronger mixed-difference statement. For \(D\subseteq S\), define
\[
W_D=\sum_{T\subseteq D}(-1)^{|D|-|T|}Z_T.
\]
It is a function of \(x_D\) whose conditional expectation given any proper subset of the coordinates in \(D\) is zero. To see the cancellation, for each missing coordinate \(i\) pair the terms indexed by \(T\) and \(T\cup\{i\}\), then integrate that coordinate. It follows that \(\mathbb E[W_DW_{D'}^{\mathsf T}]=0\) for distinct \(D,D'\), by conditioning away a coordinate in their symmetric difference. Since \(Z_T=\sum_{D\subseteq T}W_D\), inclusion–exclusion gives
\[
\sum_{T\subseteq S}(-1)^{k-|T|}E_T
=\mathbb E[W_SW_S^{\mathsf T}]\succeq0.
\]

Averaging over the site permutations keeps this inequality. For fixed \(A,B\subseteq S^c\), the averaged entry of \(M(T)|_{S^c}\) depends on \(T\) only through its size \(\ell\). Write \(M_\ell|_{S^c}\) for that entrywise restriction. The necessary matrix inequalities are therefore
\[
\sum_{\ell=0}^{k}(-1)^{k-\ell}\binom{k}{\ell}
(12/5)^\ell M_\ell|_{S^c}\succeq0,\qquad 1\le k\le 11.
\]
For entry \(A,B\), the full sign count \(r'\) remains the same for every \(\ell\), since both copies have symmetric swap outcomes on \(S\setminus T\). The \(\ell\)-term uses the same feature \(\sum_{m:\mathrm{sign}(m)=r'}q_m\binom{m_0}{\ell}\) and the same normalization \(\binom{11}{r'}^{-1}\binom{r'_0}{\ell}^{-1}\) as the individual matrix. Thus each compressed block uses only the existing count features. The [subset compression proof](four-copy-postselection-positivity.md#testing-the-whole-covariance-matrix) applies to these invariant matrices as well. Any rational direction of negative quadratic form gives a linear inequality on the count probabilities.

Summing the positive mixed-difference components over the nonempty subsets of \(S\) recovers the individual covariance inequality \(E_S-E_\varnothing\succeq0\). The mixed differences also require each component of that sum to be positive.

## Exact Fourier kernels for small postselections

If \(k\le5\) and \(R\subseteq S^c\) has \(|R|\le5-k\), then the Fourier component of every \(Z_T\) along \(\chi_R(A)=(-1)^{|A\cap R|}\) is the same constant:
\[
\sum_{A\subseteq S^c}\chi_R(A)Z_T(A)=(2/3)^k\,3^{-|R|}.
\]
For \(\ell=|T|\), the conditioned state has squared norm \(3^{-\ell}\). Its normalized reduction on any at most \(5-\ell\) sites is maximally mixed. In the Fourier sum, the sites of \(S\setminus T\) still carry their symmetric projectors. Expanding those \(k-\ell\) projectors gives the swap expectation on \(R\cup J\) for each \(J\subseteq S\setminus T\). Its conditional normalized purity is \(3^{-(|R|+|J|)}\), since \(|R|+|J|\le5-\ell\). The resulting sum, with the factor \(6^\ell3^{-2\ell}2^{-(k-\ell)}\), gives the displayed constant. Thus every nonempty mixed difference has \(\chi_R\) in its kernel. The characters from complementary subsets agree on the even patterns, so their two labels give the same kernel direction. These identities permit exact removal of the prescribed Fourier directions before testing the compressed blocks.
