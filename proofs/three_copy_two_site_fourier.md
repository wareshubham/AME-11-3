# Two-qutrit complementary Fourier energies

This strengthens the [swap-compression relaxation](three_copy_swap_compression.md) by keeping the label-resolved squared norms when nine sites are prescribed as trivial. The final two qutrits give a degree-four Fourier restriction and a partial-trace cancellation on those norms.

## The only surviving Fourier degree

Use the earlier notation with \(|S|=9\), \(|T|=2\), and normalized swap-word projectors of rank \(R_r=6^{9-a}3^a\), where the antisymmetric set \(r\subset S\) has size \(a\). For a pair of fine labels \(x,y\) on the ordered outside sites, let \(Z_r\) denote the projection of \(M_r\) on that local operator subspace. Assume at least one label is nontrivial. A pair is possible only if the ket and bra global parities on \(T\) coincide. If their common sign is \(b\), restrict \(r\) to the parity class \((-1)^a=b\).

For each \(J\subseteq S\) of size at most three, the sum of \((-1)^{|J\cap r|}M_r\) over this parity class is \(Q_bF_J\), a scalar on the parity block. Its projection into \((x,y)\) vanishes. This follows because the identity on the parity block is a sum of products of local symmetric and antisymmetric projectors, all of which are trivial labels. The characters indexed by \(|J|\le4\) are an orthogonal basis of that parity class. There is exactly one such representative of each complementary pair \((J,S\setminus J)\). Hence
\[
 Z_r=\sum_{|J|=4}\chi_r(J) B_J,
 \qquad \chi_r(J)=(-1)^{|J\cap r|}.
\]
The coefficient vectors \(B_J\) lie in the corresponding outside operator space. Both sides may be interpreted in a direct sum or ensemble average after averaging a hypothetical AME state over site permutations.

For a count law \(w_c\), define \(c_a\) by inserting \(9-a\) trivial \(SS\) labels, \(a\) trivial \(AA\) labels, and the fixed outside pair. The averaged squared norm for the specified event is
\[
 f_a=\mathbb E\|Z_r\|_F^2=\frac{6^{9-a}3^a}{\binom{11}{c_a}}w_{c_a}.
\]
The multinomial converts the total count mass into the probability of a single labeled word. The rank factor undoes the normalization of the contracted trivial projectors.

## Five exact energies for each label pair

The averaged Gram matrix \(G_{J,K}=\mathbb E\langle B_J,B_K\rangle\) is positive semidefinite and invariant under permutations of \(S\). Its entries depend only on \(|J\cap K|\), which has five possible values. Let \(D\) be the adjacency matrix on the 126 four-subsets, with adjacent pairs sharing three sites. The matrix satisfies
\[
 (D-20I)(D-11I)(D-4I)(D+I)(D+4I)=0.
\]
This can be checked by applying the product to the indicator of one fixed four-subset. Transitivity gives the identity on every column. To do the check with five coordinates, group a vector by \(h=|J\cap r|\) for any fixed set \(r\) of size \(a\). Among the 20 neighbors of \(J\), exactly \(h(5-a+h)\) decrease \(h\) and \((4-h)(a-h)\) increase it. The rest leave \(h\) unchanged.

For \(\lambda\in\{20,11,4,-1,-4\}\), the spectral projector is
\[
 P_\lambda=\prod_{\mu\ne\lambda}\frac{D-\mu I}{\lambda-\mu}.
\]
The five projectors are nonzero and span the five-dimensional invariant matrix space. Consequently \(G=\sum_\lambda g_\lambda P_\lambda\) with all \(g_\lambda\ge0\), and
\[
 f_a=\sum_\lambda\|P_\lambda\chi_r\|^2g_\lambda.
\]
For even parity the five rows use \(a=0,2,4,6,8\). For odd parity they use \(a=9,7,5,3,1\), with the same entries because \(\chi_{\bar r}=\chi_r\) in degree four. The exact ray table is

| Even weight | 20 | 11 | 4 | -1 | -4 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 126 | 0 | 0 | 0 | 0 |
| 2 | 14/9 | 40/9 | 120 | 0 | 0 |
| 4 | 2/7 | 16/7 | 96/7 | 512/21 | 256/3 |
| 6 | 2/7 | 40/7 | 72/7 | 768/7 | 0 |
| 8 | 14/9 | 1120/9 | 0 | 0 | 0 |

It is invertible over the rationals. Each complementary pair of fine labels therefore supplies five explicit linear expressions in count masses which must be nonnegative. Accounting for site interchange leaves 18 outside pairs. Pairs with two trivial labels are fixed in the earlier model, and pairs with one trivial and one adjoint label have zero mass by swap compression.

## Cancellation after tracing one copy

Let \(K\) be the single-site map tracing the second qutrit copy. On an adjoint label in swap block \((\alpha,\beta)\), with \(\alpha,\beta\in\{+1,-1\}\), its squared norm multiplier is \((3+\alpha+\beta)/4\). To derive it, apply the adjoint of \(K\) to a traceless operator \(H\) of Hilbert–Schmidt norm one, giving \(H\otimes I\), and project into the block. Expanding the two swap projectors in \(\|P_\alpha(H\otimes I)P_\beta\|_F^2\) gives the scalar. Equivariance and the unique local adjoint copy in each block identify this scalar with the squared singular value on that label. The remaining labels have no adjoint image.

The one-copy identity on \(T\) makes the adjoint–adjoint output of \(K\otimes K\) vanish. In the even-parity sector the four input pairs are adjoint \(SS,SS\), \(AA,AA\), \(SA,SA\), and \(AS,AS\). The zero-sum relation holds on Fourier coefficients, then also after applying any \(P_\lambda\) to their index. The sum of the squared norms of projected coefficients of one pair, after the partial trace, is
\[
 \operatorname{Tr}(P_\lambda)\, g_{x,y,\lambda}\, \gamma_{x,y},
 \qquad 16\gamma_{x,y}\in\{25,1,9,9\}
\]
in that order. If four vectors sum to zero, each squared norm is at most three times the sum of the other squared norms. Apply this to the projected inputs, including the permutation average, and cancel the common positive rank. This gives 20 further linear inequalities. The odd-parity input terms occur in two pairs with equal averaged norms under site interchange. The same four-term inequalities are automatic from that equality and nonnegative energies.

## Verification

The [experiment](../experiments/three_copy_two_site_fourier.py) inserts the new signed inequalities in the preceding exact model. Each row clears rational denominators and retains its integer coefficients for checking. A numerical solve can propose a basis. The exact recovery must pass every old and new constraint.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_two_site_fourier.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04n-swap-compression-basis.output.json \
      --verify experiments/r04o-two-site-fourier.output.json

## Exact result

The previous rational law violates six energy nonnegativity constraints and six partial-trace inequalities. The bounded re-fit finds a rational basis with 1,345 mass columns and 23 active higher-order constraints. It passes all 110 new inequalities, 323 earlier intervals, 11 structural zeros, three complementary-word equations, 2,002 moments through degree five, 91 swap-shape totals, and 860 realignment demands.

An independent replay constructs the full 126-dimensional adjacency matrix and its five rational spectral projectors. It checks the four one-site adjoint scalings by explicit integer matrices, derives the energy values from labeled-word probabilities, and enumerates site subsets for the lower-order moments. The strengthened relaxation is feasible for the fixed archived three-copy witness. Unrestricted AME(11,3) remains open. [Rational basis certificate](../experiments/r04o-two-site-fourier.output.json) · [Experiment and replay log](../results/experiments.jsonl)
