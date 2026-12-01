# Audit of the strict physical outer fourth-moment bound

For an unrestricted normalized pure AME state, each label is an ordered partition
`(i,J,K)` of the eleven sites with sizes `(1,5,5)`. Its parent edge is
`{J ∪ {i}, K ∪ {i}}`. The inverse recovers the shared site by intersection and
the two outer blocks by deleting it from the parents. The only ambiguity is
exchange of the outer blocks. This gives exactly two labels per unordered
edge. There are 11 × 252 labels and 1,386 edges. The fourth moment is invariant
under exchange because partial transposes on complementary factors differ by
ordinary transpose.

Writing m = 243, the moment uses normalized trace on the outer pair, of
dimension m². Its value is Tr(Γ²)/9 with ordinary operator trace on the
nine-dimensional shared-site operator space. The commutator uses normalized
trace on all eleven qutrits, of dimension 3m². Its squared norm is
2(3 − Tr(Γ²))/27. Thus the deficit from one third is 3/2 times that squared
norm. The average used by the paired-swap objective agrees with the unweighted
edge average because each edge has two labels.

The density theorem gives 303 edges with squared norm strictly above
2/125423842527. The other squared norms are nonnegative. Hence the average
deficit is strictly above
(303/1386) × (3/2) × (2/125423842527) = 101/19315271749158.

Section VI of Danielsen's classification explicitly excludes length-eleven
trace-Hermitian self-dual additive GF(9) codes of cardinality 3¹¹ and distance
six. The quantum Singleton bound for the corresponding self-dual stabilizer
parameters also gives distance at most six. Equivalently, puncturing five
coordinates is injective for distance at least six and puncturing six
coordinates would violate cardinality for distance at least seven. This
matches the classification premise in the density theorem. Danielsen is an
external theorem in this deduction.

- [Fourth-moment identity](../proofs/partial-transpose-fourth-moment.md)
- [Commutator normalization](../proofs/parent-commutator-energy.md)
- [Physical density theorem](../publications/robust-noncommutation.md)
- [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)
