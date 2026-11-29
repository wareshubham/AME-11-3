# Exact copy-factorization constraints for AME(11,3)

The copy-factorization equations are consistent over the rationals. They reduce the symmetry-reduced search from 93 free parameters to 24. The [particular solution](../certificates/three_copy_factorization.json) is a witness to the linear equations and fails positive semidefiniteness.

## A mixed-copy marginal identity

Let \(\rho=|\psi\rangle\langle\psi|\) for a putative AME state. Before twirling, the three-copy operator is \(\rho^{\otimes3}\). If \(S\) is any set of five sites and the trace acts on the other six sites **of copy three alone**, the state on the retained systems is
\[
 \rho^{\otimes2}\otimes I_{3,S}/3^5.
\]
This follows from the tensor-product form of the three-copy operator and the AME marginal on \(S\). The identity persists under the local unitary and site twirls of the [full PPT model](three_copy_ppt_sdp.md). In particular, permuting sites permutes \(S\), and the maximally mixed factor is invariant under the local unitary. Denote the twirled two- and three-copy operators by \(X_2\) and \(X_3\). Then
\[
 \operatorname{Tr}_{3,S^c}X_3 = (I_{3,S}/3^5)\otimes X_2 .
\]
This is stronger than requiring the triple marginal on \(S\), since the entire first two copies remain in the equation.

## Determining the two-copy term

The local two-copy commutant is spanned by the identity and the swap \(F\) of the two copies. Let \(e_w\) be the coefficient of any swap pattern of weight \(w\) in the site-symmetric expansion of \(X_2\). The swap moments of a pure state obey
\[
 \operatorname{Tr}(X_2F_U)=\operatorname{Tr}(\rho_U^2)
      =3^{-\min(|U|,11-|U|)}.
\]
The first equality follows by contracting the two copies on \(U\), and the second follows from the five-site marginals and equality of complementary purities. The local trace-pairing matrix of \((I,F)\) is \(\begin{pmatrix}9&3\\3&9\end{pmatrix}\), with inverse \(24^{-1}\begin{pmatrix}3&-1\\-1&3\end{pmatrix}\). Tensor inversion gives every \(e_w\) exactly. The verifier re-evaluates all twelve moments to check the solution.

## Integer linear equations

Use the [signed pair-count variables](three_copy_ppt_sdp.md) \(x_n\). The six local columns below have order \(T,A,++,+-,-+,--\), with the same normalized operator convention. To trace copy three at a site, use the columns of
\[
 R=\frac1{24}\begin{pmatrix}
  2&4&3&-1&-1&3\\
  2&-4&-1&3&3&-1
 \end{pmatrix},
\]
in the output basis \((I,F)\). For a retained site, embedding the output basis with \(I_3/3\) uses the rows of
\[
 J=\frac1{3}\begin{pmatrix}
  10&1&8&0&0&8\\
  10&-1&0&8&8&0
 \end{pmatrix}
\]
in the six-column basis. These identities follow directly by expanding the symmetric, antisymmetric and charge projectors in local copy permutations. The code checks both tables on the 27-dimensional computational basis using exact coefficients in \(\mathbb Q(\omega)\).

Fix a retained pattern of ordered-pair counts \(k\) of total size five, and an outside swap pattern of weight \(b\). Put \(D=\binom{11}{5}\binom{5}{k}\binom{6}{b}\). The left-hand side coefficient is
\[
 \frac1{4D}\sum_{n\ge k} x_n
    \prod_i\binom{n_i}{k_i}
    [z^b]\prod_i (R_{0i}+R_{1i}z)^{n_i-k_i}.
\]
The denominator accounts for the site average and the factor 4 in the definition of \(x_n\). The binomial factors count the selections of the retained pair labels, and the polynomial coefficient counts the outside swap labels. The right-hand side coefficient is
\[
 \sum_{\ell=0}^5e_{b+\ell}[z^\ell]\prod_i(J_{0i}+J_{1i}z)^{k_i}.
\]
Multiplying by \(4D24^6\) makes the left coefficients integers and leaves exact rational targets.

## Verification and scope

There are 252 retained count patterns and seven outside swap weights, giving 1,764 equations in the 151 signed variables. Sparse rational elimination gives rank 127. An independent rational RREF reproduces that rank and consistency. Exact substitution also verifies that the saved particular solution satisfies the earlier marginal equations. The solution fails 166 of the 303 original or transposed PSD blocks, so its consistency does not give a PPT extension.

As a separate exact diagnostic, 30 block diagonals vanish identically on the strengthened affine space. Their off-diagonal rows already vanish there. No block diagonal is a fixed negative constant. This diagnostic does not establish semidefinite feasibility. The [factorized SDP](three_copy_factorized_sdp.md) adds the new affine constraints to the full model and gives an exact PPT witness.

Run from the repository root:
```sh
python experiments/three_copy_factorization.py --verify certificates/three_copy_factorization.json
```
