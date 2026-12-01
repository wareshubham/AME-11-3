# Exact feasibility of the full four-copy overlap Gram model

An exact rational point satisfies all 4,603 conditioned equations, every projection bound, the 1,882 overlap inequalities, and all 91 larger-marginal bounds in the [previous model](four_copy_gram_cuts.md). It also satisfies positive semidefiniteness of all 182 full Gram blocks and all 72 centered degree-zero blocks. The [certificate](../certificates/four_copy_full_gram_sdp.json.gz) has 8,851 positive count weights.

The conic search used the union of the supports of three earlier rational witnesses and enforced exchange symmetry of the two copy pairs. The first two solver runs stopped with numerical errors. After eliminating the exact kernel directions below and selecting a numerical equality basis, a fixed-margin feasibility run converged. Rational correction on an exact coefficient matrix recovered the point. The verifier checks the original equations, inequalities, and unreduced Gram blocks using rational arithmetic. The restricted support and numerical row selection affect the search alone. An independent exact characteristic-polynomial check verifies all 254 matrices as well. After clearing denominators, it checks that every coefficient of \(\det(tI+B)\) is nonnegative. A negative eigenvalue of the real symmetric matrix would produce a positive root.

```sh
python -S experiments/four_copy_full_gram_sdp.py \
  certificates/four_copy_full_gram_sdp.json.gz --verify
```

## Weighted polynomial kernels of the Gram blocks

Fix a retained set \(A\) with \(a=|A|\le5\), its sign pattern \(\alpha\), and a subset \(S\subseteq A^c\) with \(a+|S|\le5\). Write \(P_\alpha\) for the sign projector on the retained copy pair. For a full sign pattern \(\epsilon\) extending \(\alpha\), let \(p(\epsilon)\) and \(\sigma_{\epsilon,A}\) be its probability and its conditional reduced state. Define the sign monomial \(\chi_S(\epsilon)=\prod_{j\in S}\epsilon_j\).

In the sum over the outside sign projectors, weighting by \(\chi_S\) gives the partial swap \(F_S\). The product of that swap with the original paired state can be traced over \(A^c\). By the AME condition the paired marginal on \(A\cup S\) is \(I/3^{2(a+|S|)}\), and \(\operatorname{Tr}F_S=3^{|S|}\). It follows that
\[
\sum_{\epsilon:\epsilon_A=\alpha}
p(\epsilon)\chi_S(\epsilon)\sigma_{\epsilon,A}
=
3^{-2a-|S|}P_\alpha .
\]
Taking the trace and subtracting \(P_\alpha/d_A\) from each conditional state makes the same weighted sum zero. Consequently the centered Gram matrix kills every vector of the form \(p(\epsilon) f(\epsilon_{A^c})\) for a polynomial \(f\) of degree at most \(5-a\) in the outside sign indicators. These equalities persist after site averaging. They also follow from the earlier conditioned equations by retaining the sector data on \(A\cup S\), measuring the pair exchange on \(A\) and the second swap signs on \(S\), and averaging.

In a harmonic block of degree \(h\), the alternating-pair vector is a polynomial of degree \(h\) in those indicators. On layer \(i\), multiplying it by \(\binom{i-h}{t}\) raises the degree by at most \(t\). Therefore the centered compressed block has the kernel vectors
\[
\bigl(s_{i+a_-}\binom{i-h}{t}\bigr)_i,\qquad 0\le t\le5-a-h
\]
on the allowed layers. In positive harmonic degree the centered and uncentered blocks agree.

For distinct layer sizes these vectors are independent up to the number of layers, by the Vandermonde determinant for polynomials of distinct degrees and positivity of the probabilities. The same argument on any that many coordinate layers allows us to subtract a kernel vector and make those coordinates zero. The quadratic form is unchanged. Hence positivity of the remaining principal submatrix is equivalent to positivity of the full block on the exact equality space. The empty retained set has a fixed all-one Gram matrix and needs no conic row. This removes 126 directions and leaves 171 nonempty cones. The verifier checks the 126 kernel vectors on the unreduced rational blocks. [Lean](../formalization/Ame11_3/FourCopyPairOverlaps.lean) verifies invariance of the quadratic form under adding a kernel vector.

## An equality from coherent projection within a representation profile

These Gram conditions still discard some constraints on joint sector probabilities. Consider a local representation profile with seven trivial representations \([4]\) and four two-dimensional representations \([22]\). The latter factor through \(S_3\). In its real standard representation choose the reflection eigenbasis \(e_+,e_-\), corresponding to joint signs \(++\) and \(--\). A three-cycle acts as rotation by \(120^\circ\), with cosine \(-1/2\) and sine of squared magnitude \(3/4\).

Let \(P\) be the invariant projector for the four nontrivial representation sites. The reflection fixes each of \(e_+^{\otimes4}\) and \(e_-^{\otimes4}\). Thus, for these vectors, the group average is the average of the identity and the two nonidentity rotations. The diagonal projection overlaps are both
\[
\langle e_\pm^{\otimes4},P e_\pm^{\otimes4}\rangle
=\tfrac13(1+2(-1/2)^4)=\tfrac38.
\]
The cross overlap is
\[
\langle e_+^{\otimes4},P e_-^{\otimes4}\rangle
=\tfrac23(3/4)^2=\tfrac38.
\]
Consequently the two projected vectors agree. The corresponding sign projectors, compressed to the invariant subspace, are equal. Tensoring with the identity on multiplicity spaces and summing over the same representation assignments preserves equality. The two full count probabilities therefore satisfy
\[
p_{(7,0,0,0,4,0,0,0,0)}=
p_{(7,0,0,0,0,4,0,0,0)}.
\]
The coordinates use the [joint sector order](four_copy_pair_moments.md). Lean checks the projection coefficient arithmetic and the equality of vectors from equal diagonal and cross overlaps.

The rational Gram certificate gives the all-positive count zero mass and the all-negative count strictly positive mass. The verifier checks that discrepancy exactly. Thus this linear equality is independent of the full Gram model as tested here.

More generally, for one fixed representation word with profile \(a\), let \(D_n\) be the sum of all rank-one sign-word projectors of count \(n\) and \(P_a\) the invariant projector on that representation space. The representation-conditioned measurement acts by \(P_a D_n P_a\). Linear relations between these compressed operators induce exact equations among count probabilities. They also give the operator-norm bounds
\[
p_n\le \|P_a D_n P_a\|\,p_a.
\]
This refines the earlier trace cap. The [compressed-effect calculation](four_copy_profile_effects.md) derives 756 additional relations and 3,868 tighter caps and tests them with the full Gram model.
