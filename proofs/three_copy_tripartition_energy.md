# Common tripartition Fourier energies

The [Fourier Choi](three_copy_fourier_choi.md) and [Bell compression](three_copy_bell_compression.md) bounds control Fourier energies for each chosen set of sites. The squared norm of an individual Fourier matrix also depends on a three-block partition. Exchanging the blocks preserves it. This gives an exact affine identity between five of the total energies.

## Symmetry of the three blocks

Write the partition as \((J,T,K)\) with \(S=J\cup K\) and complement \(T\). Let
\[
 e(J,T,K)=\|F_J^S\|_F^2.
\]
Exchanging \(J\) and \(K\) leaves the norm unchanged, because \(F_K^S=V_T F_J^S\).

To exchange \(J\) and \(T\), write the reduction on \(J\cup T\) as the Choi matrix of \(L\), with \(L(E_{i\ell})=R_{i\ell}\). The earlier Choi calculation equates \(e(J,T,K)\) to the squared Frobenius norm of the Choi matrix of \(L L^*\). Rearranging entries between a Choi matrix and its linear map preserves the Frobenius norm. Therefore
\[
 e(J,T,K)=\operatorname{Tr}\big((LL^*)^2\big)
         =\operatorname{Tr}\big((L^*L)^2\big).
\]
When the two blocks of the reduction are exchanged, the Choi map becomes \(L^*\) conjugated on both its input and output. For example, the exchanged block entries are \((R_{i\ell})_{ab}\), and the corresponding entries in \(L^*(E_{ab})\) are their complex conjugates. Conjugation preserves the squared singular values and hence the displayed trace. The two exchanges generate all permutations of three blocks.

After averaging over sites, write \(e_{a,b,c}\) for the common value on partitions of the corresponding sizes, with \(a\le b\le c\) and \(a+b+c=11\). If \(c\ge6\), the reduction on the union of the two smaller blocks is maximally mixed. In that orientation the Fourier matrix is \(I/(3^a 3^{2b})\), of dimension \(3^{2b}\), so
\[
 e_{a,b,c}=3^{-2(a+b)}.
\]
Only four values lack this formula. Denote them by \(u_1=e_{1,5,5},u_2=e_{2,4,5},u_3=e_{3,3,5},u_4=e_{3,4,4}\).

## One exact relation among five orders

The total Fourier energy \(N_k\) sums over indices \(J\subseteq S\). A row at order \(k\) therefore contains the term \(\binom{k}{j}e_{\operatorname{sort}(j,11-k,k-j)}\) for every \(j\). This gives

| Order | Fixed contribution | \(u_1\) | \(u_2\) | \(u_3\) | \(u_4\) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | \(12524/19683\) | 252 | 0 | 0 | 0 |
| 9 | \(1244/19683\) | 0 | 252 | 0 | 0 |
| 8 | \(362/59049\) | 0 | 0 | 112 | 70 |
| 7 | \(32/59049\) | 0 | 42 | 0 | 70 |
| 6 | \(2/59049\) | 12 | 30 | 20 | 0 |

Let \(R_k\) be \(N_k\) minus the fixed contribution in this table. The first four rows determine the four unknown values. The order-six row is equivalent to
\[
 168R_6=8R_{10}+25R_9+30R_8-30R_7.
\]
This is an equality on the underlying count probabilities since every \(N_k\) is a linear combination of the unconditional trivial-label moments from Parseval.

The previous size-specific Choi and Bell bounds apply to all possible orientations of each triple. Each one-site Bell compression also gives an interval for
\[
 e_{\operatorname{sort}(j,11-k,k-j)}
   -\frac19 e_{\operatorname{sort}(j+1,10-k,k-j)}.
\]
The factor of \(1/9\) comes from the squared norm of the compressed Fourier matrix. Substitute the fixed values, intersect intervals on proportional linear expressions, and use the first four rows of the table to eliminate the four unknown energies. The resulting model has twelve shared intervals and the exact order identity.

## Replay

The [experiment](../experiments/three_copy_tripartition_energy.py) audits the archived basis against those conditions. The checker reconstructs probabilities in rational arithmetic, checks the cumulative model, and reports the inferred values of all four tripartition energies.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_tripartition_energy.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04r-bell-compression.output.json \
      --verify experiments/r04s-tripartition-energy.output.json

## Exact result and saturation

The archived rational law passes the order identity and all twelve intervals without refitting. All four inferred energies equal \(1/177147=3^{-11}\), the common upper bound. An independent check computes the Fourier norms for 162 labeled partitions of two four-qutrit tensor controls, one with Gaussian-integer amplitudes and one exactly AME. It then reconstructs the four energies by counting labeled subsets and checks 102 ordered instances of the single-cut and compression intervals.

The saturation gives a structural condition on any hypothetical AME state with this law. For input block dimension \(h\) and output block dimension \(d\) in one of the four triples, let \(A=dL\). Both blocks have maximally mixed marginals, so \(A\) and its adjoint in normalized trace inner products are unital, completely positive and trace preserving for the respective normalized traces. The eigenvalues of \(A^*A\), as a map on the input operator space, lie in \([0,1]\) by the Schwarz inequality. Its trace is \(hdp_c\), where \(c\) is the number of sites in the remaining block. The trace of its square is \((hd)^2 e\). At \(e=3^{-11}=p_c/(hd)\), the two traces agree. Thus all eigenvalues are zero or one.

This makes \(A^*A\) a conditional expectation onto a unital matrix algebra. For a fixed element \(X\), the Schwarz inequality and normalized trace preservation give equality on \(X^*X\) and \(XX^*\). The multiplicative-domain identity then makes the fixed space closed under multiplication and adjoint. Equality of the site average to the upper bound requires saturation at every labeled partition with those sizes. In particular, orienting a \((1,5,5)\) partition with the one-qutrit block as input gives a three-dimensional unital algebra in \(M_3\), hence a diagonal algebra in some qutrit basis.

Feasibility holds for the fixed archived witness and the stated relaxation. Unrestricted AME(11,3) remains open. [Exact audit and reused basis](../experiments/r04s-tripartition-energy.output.json) · [Experiment and verification log](../results/experiments.jsonl)
