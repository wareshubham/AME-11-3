# Necessary conditions on three ternary Golay cosets

Consider a putative AME(11,3) state whose support, in a product basis, is contained in three distinct cosets of the ternary Golay code \(G\). The [two-coset obstruction](two-golay-cosets.md) requires positive mass on all three. Translate one coset to \(G\) and let \(e,f\) be the unique representatives of weight at most two for the other two. Suppose the three cosets are noncollinear in the quotient by \(G\).

## Separate Fourier inversion

For a nonidentity character of \(G\), let \(F_0,F_1,F_2\) be the three Fourier coefficients of the squared amplitudes on the translated copies of \(G\). Each ambient label \(a\) of weight at most five inducing this character on \(G\) gives
\[
F_0+\omega^{a\cdot e}F_1+\omega^{a\cdot f}F_2=0
\]
by the uniform five-site diagonal marginals. Only the ordered pair of phases is needed, so there are nine possible coefficient rows. The [exact screen](../experiments/golay_three_cosets_diagonals.cpp) constructs their \(3\times3\) minors in the integer Eisenstein basis. For each of the 728 nonidentity characters, it records which rows occur among the 21,627 ambient labels of weight at most five. It finds a nonzero minor for every nonidentity character of every one of the 29,040 noncollinear pairs of coset offsets. Hence all three distributions are constant on \(G\). For the 121 collinear pairs, the check also records how many characters lack a full-rank subsystem. [Enumeration output](../experiments/golay_three_cosets_diagonals.output.json)

## Equal masses and rank-one blocks

The support of \(e\) and \(f\) together has at most four sites, so it lies in a weight-five Golay support \(S\). On that cut use the same row and column classes as for two cosets. Both translations move only row classes, by offsets \([e]\) and \([f]\) in the row quotient. These two offsets are linearly independent: a dependence in the row quotient would represent a linear combination of \(e,f\) in the shortening of \(G\) onto \(S\), contradicting independence of the cosets modulo \(G\).

After labeling matching row and column classes by the same quotient, the three occupied blocks in each row class are at offsets \(0,[e],[f]\). The six differences between distinct offsets are distinct. Thus two column classes occurring together in a row share only that row class. Column orthogonality makes all three block ranges pairwise orthogonal, and row normalization makes their sum the identity. As in the two-coset proof, they are partial isometries.

For a coset of mass \(p_j\), the squared Frobenius norm of a block in the flattening scaled by \(\sqrt{243}\) is \(3p_j\). It is the positive rank of the block. Three positive integer ranks with sum three must each be one. Thus each coset has mass \(1/3\), all 2,187 coefficients have the same magnitude, and each monochromatic block on the selected cut factors as a rank-one matrix.

These are necessary conditions. A short-shift argument excludes the noncollinear family, and a conditional-projector argument excludes collinear families with a weight-one short representative. Collinear families with a weight-two short representative remain open. [Short-shift Fourier obstruction](golay-short-shifts.md) · [One-site flag proof](golay-flag.md)
