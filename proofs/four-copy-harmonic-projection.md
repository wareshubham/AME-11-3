# Exact separation between harmonic masses and detailed probabilities

The [linked harmonic model](four-copy-harmonic-postselection.md#aggregate-postselection-columns) has a second exact formulation. Its harmonic rows can be tested on 753 aggregate masses. A separate lift either supplies the detailed probabilities or certifies a new necessary inequality on those masses. Both stages preserve a route to an unrestricted obstruction.

## Aggregate equations

Write \(x\) for the nonnegative detailed count-orbit probabilities. Let \(G\) sum them over the groups with common sign-shape orbit and common counts of the three \(++\) irreps. The harmonic entries and the postselection rows are linear functions of \(y=Gx\). The detailed shape probabilities, all five-site moments, the antisymmetric-reference rows, and the irrep projection bounds remain constraints on \(x\).

The aggregate law itself has exact mixed factorial moments through order five. Compress the nine local labels to six by keeping the three \(++\) irreps separate and merging the irrep labels within each of \(-+,+-,--\). In order, the six unconditional probabilities are the ranks
\[
(15,15,6,18,18,9)/81.
\]
The four-copy reduction on any five sites is maximally mixed, giving these six probabilities independently. For a six-label sample count \(t\) of total five, its moment is
\[
\sum_m y_m\prod_{i=1}^{6}\binom{m_i}{t_i}
=\binom{11}{5}\binom{5}{t}\prod_{i=1}^{6}b_i^{t_i}.
\]
Here the sum can be taken over the full six-label law after splitting pair-exchange orbit masses. On the quotient, sum the two exchanged sample equations as for the detailed model. The same probabilities also obey the fixed eleven-site sign-shape law. These constraints can be combined with all harmonic blocks directly on \(y\).

## Exact lift and separation

Write the remaining detailed rows as \(Ax=b\), \(Ux\le0\), \(x\ge0\), where \(U\) contains the irrep projection bounds. For a fixed aggregate candidate \(y^\star\), solve
\[
Ax=b,\qquad Ux\le0,\qquad Gx=y^\star,\qquad x\ge0.
\]
An exact feasible lift supplies a joint certificate for the detailed rows and for every aggregate condition verified at \(y^\star\). If the lift is infeasible, a checkable rational certificate consists of multipliers \(u,v,w\) with
\[
v\ge0,\qquad A^{\mathsf T}u+U^{\mathsf T}v+G^{\mathsf T}w\ge0,\qquad
b^{\mathsf T}u+(y^\star)^{\mathsf T}w<0.
\]
Indeed, pairing the componentwise nonnegative column combination with any feasible \(x\) gives
\[
0\le b^{\mathsf T}u+v^{\mathsf T}Ux+(Gx)^{\mathsf T}w
\le b^{\mathsf T}u+(Gx)^{\mathsf T}w.
\]
Therefore the inequality \(y^{\mathsf T}w\ge-b^{\mathsf T}u\) is necessary for every aggregate law with a detailed lift and rejects \(y^\star\). The proof includes all detailed columns, including groups where the particular \(y^\star\) gives zero mass.

One can add such verified inequalities to the aggregate test alongside rational quadratic-form cuts from failed harmonic blocks. An exact aggregate infeasibility certificate using only those necessary rows would apply to every hypothetical pure AME(11,3) state. An aggregate feasibility certificate concerns the verified aggregate conditions unless it also has an exact detailed lift.

The continuation command replays each saved basis and lift dual before passing its inequality to the next solve. The new archive retains the earlier rounds and records the first round using the [complementary spectral bounds](four-copy-reference-spectral.md). Replacing the one-site right-hand sides from that round onward keeps the original row order and lets both verifiers use each round's exact constraints.

For the aggregate numerical solve, an exact row reduction on the transpose of the augmented equation matrix selects original independent equations, including their right-hand sides in the rank test. The omitted equations follow by exact row combinations. Primal recovery still checks all original rows, and dual recovery puts zero multipliers on omitted rows before checking the full system. The stronger [copy-invariant caps](four-copy-projection-overlaps.md) apply to the detailed lift from the registered round onward.
