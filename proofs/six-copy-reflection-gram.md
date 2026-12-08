# Reflection Gram constraints for six-copy contraction diagrams

The [bounded six-copy assignment](../experiments/six-copy-order-bounds/README.md) satisfies bounds on each contraction separately. Factorizing a diagram across a set of vertices gives constraints between its value and the values of two other diagrams, using the same terminal coordinates when they are available.

Let \(G\) be a permutation contraction with \(k\) ket and \(k\) bra vertices. At each site the wires form a matching from the kets to the bras. Split its vertices into two nonempty groups \(A,B\), with at most six vertices in each group. Perform all internal contractions of each group, leaving its wire values across the cut open. The original diagram is the bilinear pairing of the resulting arrays, or the Hermitian inner product after conjugating one array.

For group \(A\), construct \(D_A\) by taking a conjugate copy of its partially contracted diagram and gluing the two arrays along the open wires. Its value is the squared norm of the array. At each site, an internal edge appears once in each half of the doubled diagram. An edge that crossed the original cut becomes a wire between its vertex and its conjugate. Thus \(D_A\) is a permutation diagram with \(|A|\) ket and \(|A|\) bra copies. Define \(D_B\) similarly. This gives the necessary block
\[
 \begin{pmatrix}
 f(D_A)&f(G)\\
 \overline{f(G)}&f(D_B)
 \end{pmatrix}\succeq0 .
\]
Taking real parts and averaging over site relabelings preserves this positivity. In particular, the sign of each doubled coordinate is constrained independently of the other entries. The fixed Schmidt reductions in the existing evaluator can be applied to each of these three diagrams. All coefficients remain exact.

## Registered bounded audit

Use the rational order-bound assignment and its original row generator at the revisions containing blobs 110a2f1668a5b67b887a9f4b8f7c14f8b56b0982 for the assignment and the same main snapshot for the evaluator. Reconstruct the terminal order by the registered 30,000 backgrounds with seed 113006. For the first 20 sorted nonzero coordinates at each copy count, enumerate the splits with both parts of size at most six. Test signs of available doubled coordinates and the determinant whenever both doubled coordinates are available. Do not assign values to unlisted terminal diagrams; zero is available only for a coordinate listed in the original terminal order and omitted by the sparse assignment. Use one process, one numerical-library thread, exact fraction checks, a 240-second wall limit and 1 GiB address-space cap. Retain counts and the first exact diagnostic. This is an audit of one rational assignment, not a solve over the strengthened model.
