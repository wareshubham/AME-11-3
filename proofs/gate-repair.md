# Local gate repair of the eleven-qutrit Dahbi graph state

Let \(\lvert G\rangle\) be Dahbi's equation (56) graph state on eleven qutrits. Consider \((U_R\otimes I)\lvert G\rangle\) with \(U_R\) a unitary on a set \(R\) of physical sites. The support and matching statements below apply to this seed and arbitrary gates on the specified supports. [Dahbi, equations (56)–(58)](https://arxiv.org/html/2605.05167v3#Sx13.SS3)

## The exact seed and support filter

On a cut \(S\mid S^c\), the rank of the crossing adjacency over \(\mathbb F_3\) is the base-three logarithm of the Schmidt rank. The reduced state has a flat spectrum on its support. Gaussian elimination and a separate count of supported stabilizers agree for all 1,023 cuts of sizes 1 through 5. Every cut through size four and 456 five-site cuts are maximally mixed. The six remaining cuts have rank deficit one, twelve nonidentity weight-five stabilizers in total, and normalized purity defect \(243\operatorname{tr}(\rho_S^2)-1=2\) on each deficient cut. The mean defect over all five-site cuts is \(2/77\).

A gate entirely contained in either side of any deficient cut leaves its spectrum unchanged. Therefore a repairing support must split all six deficient cuts. Sites 1 and 2 belong to every deficient cut and every other site belongs to two. A pair splitting all six would require its two sites to have memberships summing to six, which these incidences preclude. The nine outer sites form the edges of \(K_{3,3}\) on the six deficient cuts. There are 42 eligible triples. Of these, 36 contain one central site and two disjoint outer edges, and six consist of an outer perfect matching. Thus all gates supported on one or two sites fail on this seed. The script exhausts all triples and retains the eligible ones.

## The transfer-matrix matching test

Represent a stabilizer label by \((x,Ax)\). For \(|R|=3\), distinct stabilizers have distinct restrictions outside \(R\), since their quotient would otherwise give a nonidentity stabilizer of weight at most three. If a nonidentity physical Pauli \(P\) has no matching exterior label, its expectation after the gate is zero. Otherwise, let \(q\) be the local label of the unique matching stabilizer, and \(p\) the local label of \(P\) on \(R\). Its expectation is, up to a scalar of modulus one, \(T_{p,q}=\operatorname{tr}(W_q^\dagger U_R^\dagger W_p U_R)/27\).

For each nonidentity local label \(q\), let \(m(q)\) be the smallest exterior weight of a seed stabilizer with local label \(q\), clipped to six. The necessary transfer zeros say that column \(q\) may have support only on rows \(p\ne0\) with \(\operatorname{wt}(p)\ge\max(1,6-m(q))\). The identity row and column are fixed. A nonidentity exterior label with local identity and weight at most five is already excluded by the support filter.

The traceless block of \(T\) must be unitary, so its determinant expansion needs a permutation of allowed entries. Column neighborhoods are nested by the required row weight. For each threshold \(t\), Hall's condition is exactly that the number of columns requiring weight at least \(t\) is no greater than the number of rows of weight at least \(t\). The script independently pairs rows and columns sorted by weight and threshold to confirm the counts.

All 42 triples pass. The numbers of columns requiring weights at least two and at least three are respectively \((654,104)\) on 18 supports, \((662,108)\) on 18 supports and \((660,104)\) on six supports. There are 704 and 512 rows available at those thresholds. The identity transformation fails all 12 required physical Pauli expectations on every triple. Those expectations use either six or twelve distinct transfer entries. The four-qutrit positive control permits the identity and yields six maximally mixed two-site cuts.

The result verifies the zero-pattern relaxation. A permissible permutation matrix of transfer entries need not be an adjoint action of any \(U_R\). The single-three-site repair question is open after this test.

## Reproduction

The [register](../experiments/r06-gate-repair.manifest.json) identifies the bounded command and software versions. The [output](../experiments/r06-gate-repair.output.json) stores each mask by its clipped column-wise minimum exterior weight, from which the entire matrix support and all Hall counts can be reconstructed. The evaluator was kept fixed. Independent review is pending.
