# A negative principal minor of the screened extension's partial transpose

The [product-tested extension](three_copy_ppt_pricing.md) has a negative partial transpose across a full copy. In an unnormalized local basis, the two words `11111111123` and `11111111132` give a principal submatrix
\[
\begin{pmatrix}0&c\\c&0\end{pmatrix}
\]
with a nonzero rational \(c\). The [certificate](../certificates/three_copy_ppt_negative_minor.json) records the entries and the negative determinant \(-c^2\). This excludes that extension as a PPT witness.

## Full local block representation

Use the local swap \(F\) of the first two copies and take the partial transpose \(\Gamma\) on the third. For \(j\in\{0,1,2\}\), write
\[
 a_j=\sum_i |i,j,i\rangle,\qquad b_j=\sum_i|j,i,i\rangle .
\]
The images of the two partially transposed swaps with the third copy are respectively the spans of the \(a_j\) and of the \(b_j\). The operators for these two swaps are
\[
 Q_{13}=\sum_j |a_j\rangle\langle a_j|,\qquad
 Q_{23}=\sum_j |b_j\rangle\langle b_j|.
\]
The partially transposed copies of the two cycles are \(Q_{13}F\) and \(FQ_{13}\), in the cycle convention of the verifier. Thus all six partially transposed permutations preserve the three pairwise orthogonal two-dimensional spaces \(\operatorname{span}\{a_j,b_j\}\) and act identically on them. On the orthogonal complement, the contraction operators and the cycle terms vanish. The identity and \(F\) split this complement into two scalar sectors of dimensions 15 and 6.

Use one representative for each scalar sector, namely \(|0,0,1\rangle\) and \(|0,1,2\rangle-|1,0,2\rangle\). For the two-dimensional blocks use \(a_0+b_0\) and \(a_0-b_0\). Label these four vectors \(0,1,2,3\) in that order. They are orthogonal, with squared norms \((1,2,8,4)\). The resulting matrices are related to orthonormal block matrices by a positive diagonal congruence, which preserves positive semidefiniteness.

Let \(s=1+2\omega\), where \(\omega\) is a primitive cube root of unity, so \(s^2=-3\). The columns below are the six original normalized operators in the order from the [product tests](three_copy_ppt_screen.md). The rows give matrix elements in this new local basis. The \((2,3)\) and \((3,2)\) rows must be multiplied by \(s\).

| Row and column | \(T,T\) | \(A,A\) | \(+,+\) | \(+,-\) | \(-,+\) | \(-,-\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (0,0) | 1/30 | 0 | 1/24 | 1/24 | 1/24 | 1/24 |
| (1,1) | 0 | 2/3 | 1/12 | −1/12 | −1/12 | 1/12 |
| (2,2) | 4/3 | 0 | −1/3 | −1/3 | −1/3 | −1/3 |
| (2,3) | 0 | 0 | 1/3 | −1/3 | 1/3 | −1/3 |
| (3,2) | 0 | 0 | −1/3 | −1/3 | 1/3 | 1/3 |
| (3,3) | 0 | −4/3 | 1/3 | −1/3 | −1/3 | 1/3 |

The verifier derives this table directly by acting with each transposed permutation on all 27 one-site words. It also checks the diagonal rows against the earlier normalized product-test table. For an off-diagonal entry the identity, symmetric and antisymmetric contributions vanish. The two cycle contributions are opposite, which yields the exact factor \(s\).

## Exact site averaging

The original operator is a permutation average of tensors in the six local operators. For each pair of output words in a fixed tensor block, sum the tensor products of the local matrix elements over all assignments of the output pair labels. Divide by the count of these assignments. The verifier performs this average using coefficient extraction from a polynomial in six variables. For even-parity row and column words, the number of off-diagonal factors is even, so their combined factor is the rational integer \((-3)^{k}\), where the number of off-diagonal factors is \(2k\).

For the certified minor the nine scalar factors are all in the antisymmetric trace-free sector. The remaining two positions are in the two-dimensional sector with opposite swap parities in each basis word. These words are distinct, have even global swap parity, and both diagonal expectations vanish. The verifier also forms their matrix elements by direct enumeration of the site assignments, without the polynomial transform, and checks the original orbit coefficients against literal word expansion.

Run from the repository root:

```sh
python experiments/three_copy_ppt_blocks.py certificates/three_copy_ppt_product_extension.json --verify certificates/three_copy_ppt_negative_minor.json
```

This test concerns one extension. The full local block representation can also be used to impose semidefinite constraints in a search for other extensions. A [different rational extension](three_copy_factorized_sdp.md) passes the full test. Unrestricted AME(11,3) existence remains open.
