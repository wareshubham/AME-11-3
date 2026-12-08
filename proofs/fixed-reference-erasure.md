# An exact purity target on ten qutrits

Fix a single reference qutrit \(C\). There is an explicit compact convex set \(\mathcal K\) of ten-qutrit Hermitian matrices such that
\[
 \mathrm{AME}(11,3)\text{ exists}\quad\Longleftrightarrow\quad
       \max_{P\in\mathcal K}\operatorname{Tr}(P^2)=3 .
\]
The argument uses the rank-three equality case of a spectral cap, plus an identity that detects correlations with the same reference on all cuts. Purity maximization over this set is still a nonconvex optimization problem.

## One erased square sees two cuts

Use a normalized pure state on \(C,A,B\), where \(C\) is a qutrit and the other systems have the same dimension \(m\). Write \(A=Ej\) with \(j\) a qutrit of dimension three. Put \(s=m/3\) and
\[
 X=m\rho_{AB}^{T_B},\qquad F=\operatorname{Tr}_j X^2 .
\]
First assume that \(C,A,B\) separately have maximally mixed marginals. The following exact relation tests the smaller marginal that contains the reference. Define
\[
 D=3s\operatorname{Tr}(\rho_{CE}^2)-1,\qquad
 L=\frac{\operatorname{Tr}[(F-I)^2]}{sm}.
\]
Then
\[
 \frac{D^2}{8}\ \le\ \operatorname{Tr}(G_E^2)\ \le\
 L=\operatorname{Tr}(G_E G_B)\ \le\ D. \tag{1}
\]
In particular \(F=I\) if and only if \(\rho_{CE}=I/(3s)\) under these balanced marginal assumptions.

Here are the definitions and proof. For \(S=E,A,B\), use the real space of Hermitian matrices with normalized trace inner product. Write \(d_S=\dim S\) and set
\[
 T_S(H)=d_S\operatorname{Tr}_C[(H\otimes I)\rho_{CS}],\qquad
 G_S=T_S^*T_S\big|_{\operatorname{Tr} H=0}.
\]
These maps are unital and trace preserving for normalized traces. They are contractions in Hilbert–Schmidt norm: composing the input with transposition gives a unital completely positive map, so Schwarz followed by trace preservation gives this claim. Input transposition is an isometry.

The [complementary Gram identity](parent-commutator-energy.md) gives \(G_A=G_B\). In brief, postselection on a rank-one reference projection leaves a pure vector on \(AB\), whose two reductions have equal purity. Thus the quadratic form of the difference of the full Grams vanishes on rank-one projections. The difference kills identity. For two orthogonal rank-one projections their sum is identity minus a third rank-one projection because the reference has dimension three. Polarization and spectral decomposition extend the equality to all Hermitian inputs. Also \(T_E=(\operatorname{Tr}_j/3)T_A\); normalized partial trace is a contraction. Therefore \(0\preceq G_E\preceq G_A=G_B\preceq I\).

Choose \(H_0=I,H_1,\ldots,H_8\) orthonormal for normalized trace on \(C\). Then \(\rho_{CS}=(3d_S)^{-1}\sum_a H_a\otimes T_S(H_a)\). The [traced-square factorization](nested-partial-transpose-spectra.md#direct-contraction-with-the-omitted-site) gives
\[
 F-I=\sum_{a=1}^8 T_E(H_a)\otimes T_B(H_a)^T ,
\]
since \(m^2/(3sm)=1\). Taking its normalized squared norm gives \(L=\operatorname{Tr}(G_E G_B)\). The same expansion of \(\rho_{CE}\) gives \(D=\operatorname{Tr}G_E\). Positivity and Cauchy–Schwarz on the eight logical directions give (1). No inverse or strict positivity of a channel Gram is required.

## A fixed choice of 252 tests

Take \(m=243\) and keep \(C\) fixed throughout. Let \(A\) range over all 252 physical five-sets and \(B\) be its physical complement. Choose one \(j(A)\in A\) so that every one of the 210 physical four-sets occurs as \(A\setminus\{j(A)\}\). Such a choice exists. In the inclusion graph each four-set is incident to six five-sets and each five-set contains five four-sets. Any family of four-sets therefore has at least \(6/5\) times as many neighbors as members. Hall's theorem supplies a matching, and the remaining five-sets may erase any site. The [checker](../experiments/fixed-reference-erasure/check.py) gives a deterministic matching.

Suppose a normalized pure tensor satisfies all 252 equations \(F_A=I\). The trace of one gives \(\operatorname{Tr}\rho_C^2=1/3\), by complementary purity and invariance under partial transpose. Consequently \(\rho_{AB}^2=\rho_{AB}/3\). For each test, tracing over \(E\) gives \((m/3)I_B=(m^2/3)\rho_B^T\), using the partial-trace square identity on all of \(A\). Thus all 252 physical five-sets are flat, since each appears as \(B\). This establishes the balanced marginal hypotheses needed for (1) simultaneously. Equation (1) now gives flatness for all 210 reference-containing five-sets by the matching. Conversely an AME tensor satisfies every erasure equation by the traced-square factorization. This argument covers all 462 ordinary marginals with the same purification.

## The convex set and its endpoint

Write \(I_N\) for identity on the ten physical sites, \(N=3^{10}\). Impose
\[
 0\preceq P\preceq I_N,\qquad \operatorname{Tr}P=3,\qquad
 \operatorname{Tr}_{j(A)}[(81P^{T_B})^2]\preceq I_{3^9}
       \quad\text{for the 252 choices above}. \tag{2}
\]
These are linear matrix inequalities after a Schur complement. If \(Y=81P^{T_B}\), stack the three block columns \(Y(|u\rangle_j\otimes I)\) vertically into a rectangular matrix \(M\). Then \(M^\dagger M=\operatorname{Tr}_j Y^2\). The block matrix with identity on each diagonal and off-diagonal blocks \(M,M^\dagger\) is positive exactly when \(M^\dagger M\preceq I\). The set is compact and contains \(3I_N/N\).

An AME vector gives \(P=3\rho_{AB}\) of trace and purity three and meets (2). Conversely, if a feasible \(P\) has purity three, its eigenvalues lie in \([0,1]\) and sum to the sum of their squares. Hence it is a rank-three orthogonal projector. Purify \(P/3\) with one qutrit. Each left side of (2) has trace \(81^2\operatorname{Tr}(P^2)=3^9\). Every positive matrix gap in (2) now has zero trace, so every erased square equals the identity. The preceding covering theorem proves that this purification is AME. Compactness gives attainment. A strict global upper bound below three would prove unrestricted nonexistence. The tested segment below only bounds the objective along one line.
