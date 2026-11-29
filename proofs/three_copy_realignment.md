# Weighted realignment of the three-copy relaxation

An exact extension of the archived [factorized three-copy PPT witness](three_copy_factorized_sdp.md) satisfies a family of realignment inequalities coupled to five-site moments of a four-copy operator vector. This establishes feasibility for those additional necessary conditions. The unrestricted AME(11,3) problem remains open.

## Sector inequality

For a hypothetical AME state with rank-one projector \(\rho\), write \(Y=\rho^{\otimes2}\) and let \(X_3\) be the local-unitary and site-permutation average of \(Y\otimes\rho\). Realign \(X_3\) as the operator map \(R(A)=\operatorname{Tr}_3((I\otimes A)X_3)\), with Hilbert–Schmidt norms on either side. Each operator support \(S\) in the domain, with identity on \(S^c\) and traceless operators on \(S\), is a distinct local-unitary irrep of dimension \(d_S=8^{|S|}\). Covariance implies \(R^\dagger R=\alpha_{|S|}I\) on that sector. Site symmetry makes the scalar depend only on \(|S|\).

Let \(q_s=\|\Pi_S\rho\|_F^2\) for \(|S|=s\). Orthogonal projection onto operators supported within \(T\) has squared norm \(3^{-(11-|T|)}\operatorname{Tr}(\rho_T^2)\). Inclusion–exclusion therefore gives

\[
q_s=\sum_{j=0}^s(-1)^{s-j}\binom{s}{j}3^{-(11-j)-\min(j,11-j)}.
\]

In particular \(q_0=3^{-11}\) and \(q_1,\ldots,q_5=0\). The two-copy output operator space decomposes into local isotypic sectors. Let \(P'_S\) select the trivial output representation off \(S\) and the adjoint output isotypic space on \(S\). Before averaging, this block of the realigned map is rank one, \(A\mapsto \langle\Pi_S\rho,A\rangle P'_S Y\), and has nuclear norm \(\sqrt{q_s}\|P'_S Y\|_F\). The triangle inequality under local-unitary averaging and Cauchy–Schwarz under site averaging bound the squared nuclear norm after averaging by \(q_s\) times the site average of \(\|P'_S Y\|_F^2\). The same argument permits the computational conjugation average of the archived model. Schur's lemma gives the squared nuclear norm of the averaged block as \(d_S^2\alpha_s\). When \(q_s=0\), the whole block vanishes.

At a site, \(\mathbb C^3\otimes\mathbb C^3=6\oplus\bar 3\). Its operator space has two trivial copies and four eight-dimensional adjoint copies, with other irreps of dimensions 27, 10, and 10. The coarse local isotypic labels thus have ranks \(2,32,47\) summing to 81. Viewed as a vector in operator space, \(Y\) is the tensor product of two ket copies and two conjugate copies of the AME vector. On any at most five sites its reduced density matrix is the identity divided by the local dimension to the appropriate power. Measuring the coarse labels gives a five-wise independent law with probabilities \(2/81,32/81,47/81\). Let \(m_{a,b,c}\) be its site-symmetrized count probabilities, \(a+b+c=11\). The realignment bound above gives

\[
\binom{11}{s}8^{2s}\alpha_s/q_s\ \le\ m_{11-s,s,0}\qquad (q_s>0).
\]

The all-trivial output probability is \(\|X_2\|_F^2\), because orthogonal projection onto the local-unitary commutant is Haar averaging and the two-copy swap moments already depend only on the size of their support. Applying the same realignment argument to the twirled rank-one map of \(\rho\otimes\rho\) gives \(\|X_2\|_F^2=\sum_s\binom{11}{s}q_s^2/8^s\). An immediate weaker bound on the sum of all weighted demands is \((34/81)^5\), by ignoring the labels on six sites.

## Exact contraction and probability checks

Construct the six [normalized local pair operators](three_copy_ppt_sdp.md) from the copy permutations over \(\mathbb Q(\omega)\), with \(\omega^2+\omega+1=0\). Contract the third copy with \(I\) or \(\operatorname{diag}(1,-1,0)\). Orthogonalization gives a local operator basis of rank two and four, respectively. Substitute the six corresponding coordinates in the degree-eleven site-count polynomial of \(X_3\). Divide each coefficient by four times the multinomial site count to recover its per-word value. Squared norms use the product of local basis norms, the number of words for a fixed input support, and the input normalization \(3^{11-s}2^s\). The identity contractions also agree with the independent trace table for copy factorization.

For the two-qutrit Bell control, exact direct labeled contraction agrees on all four supports. It gives \(\alpha_0=2/729,\alpha_1=0,\alpha_2=1/11664\). The trivial and adjoint weighted demands saturate their probabilities \(2/81\) and \(32/81\), respectively.

For the archived eleven-qutrit witness, the total weighted demand is approximately \(2.26115\times10^{-5}\), below the simple cap of approximately \(0.0130308\). The stronger 78-variable count constraints admit an exact rational probability vector. Its independent verifier checks nonnegativity, the seven sector bounds, the fixed trivial count and all 56 mixed factorial moments of degree at most five:

\[
\sum_{a+b+c=11} m_{a,b,c}\binom ai\binom bj\binom c\ell
=
\binom{11}{i,j,\ell,11-i-j-\ell}(2/81)^i(32/81)^j(47/81)^\ell.
\]

The [saved report](../experiments/r04i-realignment.output.json) records the rational sector norms, demands, and budget. Run the exact verifier from the repository root:

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_realignment.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04i-realignment.output.json --verify
