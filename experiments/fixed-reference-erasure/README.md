# Fixed-reference test for a pure eleven-qutrit tensor

## Registered question

Starting from main `248c9b1`, test whether erasing a site from a balanced partial transpose at one fixed omitted qutrit can detect all 210 reference-containing marginal defects as well as the 252 physical defects. The earlier argument used one test per target set with an adjustable omitted site. The input for the new implication is a single pure tensor. Use the equality of the two qutrit-input channel Grams on a balanced partition and the exact erasure contraction. Seek an exact implication, a bound on the squared defect, or a counterexample.

Construct a fixed covering of four-site erasures by five-site sets, with one erased site per oriented physical five-site cut. Check the covering combinatorially. As a near-solution trial, apply the criterion to the eleven-qutrit Dahbi graph with site 1 omitted. Compute erased squares from finite-field symplectic radicals independently of ordinary cut ranks, and verify the defect locations against every one of the 462 direct flattenings. Check normalization and the proposed bounds independently on an exact positive small AME control and on complex nonstabilizer tensors with balanced block marginals. The graph input and the earlier frame comparison are at [the cross-cut experiment](../cross_cut_frames.py). An exclusion for this tensor permits inference only about this tensor and equivalent purifications.

Use one CPU, 256 MiB address space and 60 seconds per control. No random search. Run from the repository root with `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 taskset -c 0 timeout 60s prlimit --as=268435456 python3 -B experiments/fixed-reference-erasure/check.py`. Save the exact counts and bounds in `result.json` beside the script, and the proof in `proofs/fixed-reference-erasure.md`.

## Purity endpoint on the same graph trial

Use the one-reference implication to relax each erased-square equality to an operator upper bound and keep a ten-site effect of trace three. Determine whether reaching purity three forces equality throughout. For the same graph input test the segment from the maximally mixed effect to its rank-three support projector, with exact arithmetic. Compute the radical of the traced first power as well as of the traced square. Check the positive-eigenvalue overlap needed to decide the endpoint of the entire segment. Compare the candidate parameter 72/125, its purity and the boundary polynomial, and replay the graph and tensor controls with the same command and limits. A failure on this segment has no unrestricted implication.

## Exact outcome

The fixed-reference criterion is equivalent to AME on a pure tensor. Once the reference and both five-site blocks are flat, the normalized erasure defect is \(\operatorname{Tr}(G_E G_B)\), with \(0\preceq G_E\preceq G_B\preceq I\). Thus a zero certifies flatness of the reference together with four specified physical sites. A covering by 252 chosen erasures checks every ordinary five-site marginal. On ten-site effects of trace three, this yields the exact global target \(\max\operatorname{Tr}P^2=3\) over a compact set given by matrix inequalities. [Theorem and definitions](../../proofs/fixed-reference-erasure.md)

For the Dahbi graph, all 252 physical five-site marginals are flat. The selected erasures have 246 zero losses and six losses of two. Their locations agree with an independent check of all 462 cut ranks. Over all five possible erasures per oriented split, 1,224 passed and 36 failed. The six reference defects each appeared six times. Independent dense partial transposes in exact Eisenstein arithmetic gave zero loss on all 12 erasures of the five-qutrit cycle. A five-qutrit graph with a leaf gave three losses of two, and its three failing erased squares equaled three times the square of the corresponding traced first power. Direct complex density-matrix calculations on three more balanced controls checked the Gram identity, including the case \(D=2/27, L=2/81\). These controls are nonstabilizer states: disjoint monomial supports and the applied logical rotation give nonzero computational amplitudes of unequal modulus. [Exact output](result.json)

### Exact boundary on the graph segment

Let \(P_0\) be the graph's ten-site rank-three support projector, \(N=3^{10}\), and \(P_t=tP_0+(1-t)3I/N\), with \(0\le t\le1\). Put \(Y_0=81P_0^{T_B}\), \(F_0=\operatorname{Tr}_j Y_0^2\), and \(K=\operatorname{Tr}_jY_0\). The erased square for \(P_t\) is
\[
 t^2F_0+2t(1-t)K/243+3(1-t)^2I/243^2 .
\]

Here the squared terms can be found exactly using qutrit Weyl matrices \(D(x,z)=\omega^{x\cdot z/2}X^xZ^z\), with exponent arithmetic in the ternary field. A graph's label \((x,\Gamma x)\) has zero additive phase in this convention. Tracing out the reference leaves the physical subgroup with reference label zero. Transposing the five-set flips its shift coordinates. Call the resulting nine-dimensional label space \(V\). Then \(Y_0=3^{-5}\sum_{u\in V} D(u)\). For any linear label space \(W\), the square of the unscaled sum equals \(|W|\sum_{u\in\operatorname{rad}W}D(u)\): the coefficient of \(D(u)\) is a character sum over \(W\), nonzero exactly when \(u\) is symplectically orthogonal to \(W\). This algebraic contraction is independent of the ordinary crossing-matrix ranks used to audit the five-site marginals.

Let \(V_j\) contain the labels of \(V\) that vanish on \(j\), deleting that site when forming operators on the other nine. Hence \(F_0=\sum_{u\in V_j\cap\operatorname{rad} V}D(u)\) and \(K=3^{-4}\sum_{u\in V_j}D(u)\). The checker finds \(\dim V_j=7\) and \(\dim\operatorname{rad}V_j=1\) in all 1,260 cases, so \(K^2\) is the orthogonal projector obtained by averaging the three Weyl matrices on this radical. On a failing case the surviving radical of \(V\) is the same line, so \(F_0=3K^2\). On a passing case \(F_0=I\). The eigenvalues of \(K\) belong to \(\{-1,0,1\}\) and its trace is 243, ensuring a positive unit eigenvalue. Thus the maximum over the selected tests of the largest eigenvalue is exactly
\[
 3t^2+2t(1-t)/243+3(1-t)^2/243^2 .
\]
The selected set includes a failing case. Its positive unit eigenvector attains this bound and every passing case obeys it.

The segment is feasible up to the positive root of \(29444t^2+80t-9841=0\). Purity is \(3t^2+(1-t^2)/6561\), increasing on this interval. At \(t=72/125\), the inequalities give a ten-site feasible point of purity \(102047113/102515625\). The root is below \(577/1000\), so purity stays below \(364094921/364500000<1\) throughout the feasible segment. The unrestricted target is three. Only the lower bound from the explicit feasible point transfers to the unrestricted maximum. [Replay code](check.py)
