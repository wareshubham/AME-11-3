# An eight-copy constraint from the rank of labeled cut covariances

At a fixed reference qutrit of a hypothetical AME(11,3) state, the [labeled conditional purity covariance](common-reference-purity-covariance.md) has rank at most 27. Averaging the covariance over site permutations can increase its rank. The following inequality retains a consequence of the labeled rank after averaging by using second moments of covariance entries.

## Three invariant spaces of cuts

The conditional state on the ten remaining sites is pure, so complementary five-sets have identical purity functions. Index the covariance matrix \(C\) by the 126 unordered complementary pairs. Let \(A\) be the adjacency matrix that joins two different pairs if representatives have intersection of size four. Equivalently some representatives have intersection of size one. Each vertex has 25 neighbors.

For verification of the intersection parameters, fix representatives \(J,K\). A neighbor of \(J\) has a unique representative obtained by replacing one element of \(J\). If \(|J\cap K|=4\), eight replacements stay adjacent to \(K\): replace the one element of \(J\setminus K\) by one outside \(J\cup K\), or replace an intersection element by the one in \(K\setminus J\). If \(|J\cap K|=3\), four replacements work: remove an element of \(J\setminus K\) and add one from \(K\setminus J\). In either case no replacement reaches intersection one, so these lists exhaust the common neighbors. Thus
\[
 A^2=21I+4A+4\mathbf J
\]
with \(\mathbf J\) the all-ones matrix. The constant direction \(P_0=\mathbf J/126\) has eigenvalue 25. On its orthogonal complement the two eigenvalues are 7 and \(-3\), with ranks 35 and 90 from \(\operatorname{Tr}A=0\). Their orthogonal projections are
\[
 P_7=(A+3I-28P_0)/10,\qquad
 P_{-3}=(7I-A+18P_0)/10.
\]

Let \(\bar C\) be the average of \(C\) under permutations of the ten sites. There are three orbits of ordered pairs of labels, so \(\bar C\) lies in the span of \(I,A,\mathbf J\). If \(t_s=\operatorname{Tr}(P_s C)\) and \(r_s\) is the rank of \(P_s\), then \(\bar C=\sum_{s\in\{0,7,-3\}}(t_s/r_s)P_s\). These sector traces are linear observables on the site-averaged four-copy covariance.

## Rank forces variation beyond the site average

Each principal compression \(P_s C P_s\) is positive and has rank at most \(\min(27,r_s)\). Its trace is \(t_s\). Thus
\[
 \operatorname{Tr}[(P_s C P_s)^2]\ \ge\
 \frac{t_s^2}{\min(27,r_s)}.
\]
This is Cauchy–Schwarz on its nonzero eigenvalues. The diagonal and off-diagonal blocks for the three projections are Hilbert–Schmidt orthogonal. Expanding the difference from the site average therefore gives
\[
 \|C-\bar C\|_F^2
 \ \ge\
 \left(\frac1{27}-\frac1{35}\right)t_7^2+
 \left(\frac1{27}-\frac1{90}\right)t_{-3}^2 .
 \tag{1}
\]
Indeed the squared norm of the \(s\)-diagonal block after subtracting its average is \(\operatorname{Tr}[(P_s C P_s)^2]-t_s^2/r_s\). The first block contributes zero and the off-diagonal blocks are nonnegative. Thus mass in either nonconstant sector gives a quantitative lower bound on the variation hidden by site averaging.

## Use in a moment relaxation

For each \(s\), let \(B_s\) be the average of \(\operatorname{Tr}[(P_s C P_s)^2]\) over the eleven reference choices, and \(T_s\) the average of \(t_s\). The scalar inequality and Jensen's inequality give
\[
 \begin{pmatrix}
 \min(27,r_s) & T_s\\
 T_s & B_s
 \end{pmatrix}\succeq0.
\]
Each \(C_{JK}\) is an affine linear four-copy expectation by the [mixed paired-swap calculation](paired-swap-mixed-covariance-rows.md). Products of two entries are affine linear in expectations on eight copies, using identity on unused copies for terms of degree less than eight. Hence \(B_s\) is accessible in an eight-copy relaxation, while \(T_s\) uses four copies. No rank bound on the averaged covariance is needed.

The rank condition in isolation cannot restrict the convex cone of averaged positive invariant matrices. To see this, a rank-one positive matrix supported in any one of the three invariant spaces averages to the normalized projection onto that space, scaled by its trace. Nonnegative combinations give every positive matrix in the span of \(I,A,\mathbf J\). The second-moment inequality retains information that would be lost by imposing rank only before a convex average. The new constraints have not been tested in an eight-copy feasibility model.

## Joint sector constraint

The three sector tests can be coupled by retaining the off-diagonal block norms. For each reference let
\[
 B_{st}(C)=\operatorname{Tr}(P_s C P_t C)=\|P_s C P_t\|_F^2,
 \qquad t_s(C)=\operatorname{Tr}(P_sC).
\]
Here \(s,t\) range over \(0,7,-3\). Let \(\mathcal B_{st}\) and \(\mathcal T_s\) be their respective averages over the eleven references. Then the following joint constraint is necessary:
\[
 \begin{pmatrix}
 27 & \mathcal T^{\mathsf T}\\
 \mathcal T & \mathcal B
 \end{pmatrix}\succeq0.
 \tag{2}
\]
To prove it, for any real coefficients \(a_s\) put \(D=\sum_s a_s P_s\) and \(Y=C^{1/2}D C^{1/2}\). Even when some \(a_s\) are negative, \(Y\) is Hermitian of rank at most 27. Its trace is \(\sum_s a_s t_s(C)\) and its squared Hilbert–Schmidt norm is \(\operatorname{Tr}(Y^2)=\sum_{s,t}a_s B_{st}(C)a_t\). Cauchy–Schwarz on the at most 27 nonzero eigenvalues gives \(\operatorname{Tr}(Y^2)\ge(\operatorname{Tr}Y)^2/27\). Averaging this inequality and using Jensen gives (2) by Schur complement. The entries of \(\mathcal B\) are again eight-copy expectations and the entries of \(\mathcal T\) are four-copy expectations. The scalar bound at \(s=0\), which uses its rank one, can be retained alongside (2).

In particular separate sector tests do not imply (2). For example, two nonconstant sectors with trace one each, squared block norms \(1/27\) each and cross-block norm zero pass their individual lower bounds. The sum of their squared block norms is \(2/27\), which violates the joint lower bound \(4/27\) in the direction that adds the two sectors. This captures the shared rank budget across different spaces even after averaging.
