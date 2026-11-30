# Two ternary Golay cosets cannot support AME(11,3)

Let \(G\) be the ternary \([11,6,5]\) Golay code. A normalized pure state supported in two cosets of \(G\) in a product basis cannot be AME(11,3). The amplitudes may have arbitrary complex values, including zero. A local symbol translation makes one coset \(G\). The proof below handles positive total mass on both cosets. The [single-coset obstruction](golay-continuous.md) handles the remaining case: the atom cap and 729 available words force uniform positive probabilities when only one coset is occupied.

## The diagonal constraints force constant modulus on each occupied coset

Let \(p_0(x)\) and \(p_1(x)\) be the squared magnitudes at \(x\) and \(x+e\) for \(x\in G\). For any nonzero \(a\in\mathbb F_3^{11}\) of weight at most five, uniform computational-basis five-site diagonals give
\[
\sum_{x\in G}p_0(x)\omega^{a\cdot x}
+\omega^{a\cdot e}\sum_{x\in G}p_1(x)\omega^{a\cdot x}=0.
\]
The two sums depend only on the character induced on \(G\) by \(a\). If two representatives of the same nonidentity character have distinct values of \(a\cdot e\), subtraction shows both Fourier coefficients are zero.

The [finite Fourier checker](../experiments/golay_two_cosets_diagonals.py) enumerates the 21,627 ambient labels of weight at most five and their 729 possible characters on the six generator coordinates of \(G\). For every one of the 242 nonzero coset offsets represented by a word \(e\) of weight at most two, each nonidentity character has representatives with at least two distinct values of \(a\cdot e\). Thus all nonidentity Fourier coefficients of both distributions vanish. Fourier inversion on \(G\) makes \(p_0\) and \(p_1\) constant separately. Positive mass on both cosets gives a nonzero entry at every position of both. See the [exact enumeration result](../experiments/golay_two_cosets_diagonals.output.json).

## A cut with two blocks per row group

The minimum distance five makes the words of weight at most two distinct modulo \(G\), and their number \(243\) equals the number of cosets. Take \(e\) to be the unique such representative of the nonzero coset difference. Its support lies in a weight-five support \(S\) of \(G\), because the weight-five supports form a Steiner system \(S(4,5,11)\). The [exact checker](../experiments/golay_two_cosets.py) verifies these design data for the generator used in the repository.

Write \(T=S^c\). The code shortenings onto \(S\) and \(T\) are both lines. The first statement follows from minimum distance five and the choice of \(S\). The second follows because the five-site projection is onto, so its kernel has dimension one. Quotient the 243 rows by the first line and the 243 used columns by the second line. The support from \(G\) connects each of the 81 row classes to a single matching column class, filling its entire \(3\times3\) block. The second coset translates the row classes by \([e]\), leaving the column classes unchanged. This translation has order three and no fixed point, since \(e\ne0\) has weight at most two and cannot lie in the first shortening. There are therefore 27 components, each with three row classes and three column classes, with one diagonal and one cyclically offset block per row class.

## A constant-modulus rank-two partial isometry would be needed

Scale the flattening by \(\sqrt{243}\). If the \(S\) marginal were maximally mixed, each \(9\times9\) component on the used columns would be unitary. Denote the two blocks in its \(i\)-th row class by \(A_i\) and \(B_i\). The two column classes they occupy share only that row class. Orthogonality of those columns gives \(A_i^\dagger B_i=0\), so the ranges are orthogonal. Row normalization gives \(A_iA_i^\dagger+B_iB_i^\dagger=I_3\). On either orthogonal range the corresponding summand acts as the identity. Both blocks are partial isometries, with ranks equal to their squared Frobenius norms \(3p\) and \(3(1-p)\). Both ranks are positive, so one is two.

Let \(C\) be the resulting constant-modulus rank-two \(3\times3\) partial isometry. Its two Gram projections \(CC^\dagger\) and \(C^\dagger C\) have diagonal \(2/3\). Both unit null vectors have each coordinate of modulus \(1/\sqrt3\), so multiplication by diagonal unitaries makes both null vectors proportional to the all-ones vector. Every row and column then sums to zero. Three equal-modulus complex entries that sum to zero form a scaled permutation of \(1,\omega,\omega^2\). Fixing the first column shows that all rows use the same scaled root set. Column sums make each later row a derangement of the first. The two derangements of three symbols are cyclic shifts of the symbols, which multiply the first row by \(\omega\) or \(\omega^2\). Thus \(C\) has rank one, a contradiction.

The finite cut geometry is checked in the [recorded output](../experiments/golay_two_cosets.output.json). A separate full ternary digit enumeration with bitset reduction verifies the Fourier calculation. The analytic argument is available for independent review. The result leaves unions of three or more cosets and unrestricted support open. [Independent check log](../results/experiments.jsonl)
