# Exact commutator identity for a shared qutrit

Let $\psi$ be a normalized pure state on $i,J,K$, of dimensions $3,m,m$, whose three block marginals are maximally mixed. Let $P=m\rho_{iJ}$ and $Q=m\rho_{iK}$ be the two marginal projections, lifted to the full space when multiplied. Write $\tau_d$ for normalized matrix trace and $\mathbb E_{JK}=\mathrm{id}_i\otimes\tau_m\otimes\tau_m$ for normalized partial trace. First consider any such balanced tripartition.

## The complementary Choi Grams coincide

Define the Choi maps $A:M_3\to M_m$ for $P$ and $B:M_3\to M_m$ for $Q$ using the same input basis. Thus $A(X)=\operatorname{Tr}_i[(X^{\mathsf T}\otimes I)P]$. Both maps are unital and preserve normalized trace. Their Grams $\Gamma_A=A^*A$ and $\Gamma_B=B^*B$ use the normalized Hilbert–Schmidt inner products. Both fix identity and are positive contractions by Schwarz. The operator trace of each is three, since their Choi matrices are projections of normalized trace $1/3$.

For any rank-one projection $R=|v\rangle\langle v|$ on $i$, the matrices $A(R)$ and $B(R)$ are the two reductions of the unnormalized pure conditional state $(\langle\overline v|\otimes I)\psi$, each scaled by $m$. The reductions have the same nonzero eigenvalues, hence $\langle R,(\Gamma_A-\Gamma_B)R\rangle_{\tau_3}=0$. Let $D_0=\Gamma_A-\Gamma_B$, so $D_0 I=0$. For orthogonal rank-one projections $R,S$, their sum is $I-T$ for a rank-one projection $T$. Its quadratic form under $D_0$ also vanishes. Polarization gives $\langle R,D_0 S\rangle_{\tau_3}=0$. Spectral decomposition of any Hermitian $X$ into orthogonal rank-one projections now gives $\langle X,D_0 X\rangle_{\tau_3}=0$. This proves $\Gamma_A=\Gamma_B$ on the real Hermitian space, and therefore on its complexification. Call the common Gram $\Gamma$.

Let $G$ be $\Gamma$ restricted to traceless matrices. In a normalized Hilbert–Schmidt orthonormal Hermitian eigenbasis $X_a$, $1\le a\le8$, write $G X_a=\lambda_a X_a$. Then $\sum_a\lambda_a=2$. Put $Y_a=X_a^{\mathsf T}$. The Choi expansions are
$$
P=\tfrac13\left(I+\sum_aY_a\otimes A(X_a)\right),\qquad
Q=\tfrac13\left(I+\sum_aY_a\otimes B(X_a)\right).
$$
Tracing out the outer block of $P^2=P$ with normalized trace gives
$$
\sum_a\lambda_a Y_a^2=2I_i,
$$
because $A(X_a)$ is traceless and its Gram in this eigenbasis is diagonal.

## Two exact local operator identities

Define $M=\sum_a\lambda_a^2Y_a^2$ and $\delta=3-\operatorname{Tr}(\Gamma^2)=2-\operatorname{Tr}(G^2)$, where $\operatorname{Tr}$ here is the trace of a linear operator on matrices. Then
$$
\mathbb E_{JK}(PQPQ)=\frac{I_i+M}{27},\qquad
\mathbb E_{JK}\bigl([P,Q]^\dagger[P,Q]\bigr)
=\frac{2}{27}\sum_a\lambda_a(1-\lambda_a)Y_a^2.
$$

To prove the first identity, expand both projectors using their common Gram basis. Normalized traces over $J,K$ leave matching indices, so
$$
81\,\mathbb E_{JK}(PQPQ)=5I_i+S,\qquad
S=\sum_{a,b}\lambda_a\lambda_bY_aY_bY_aY_b.
$$
The same expression holds for $QPQP$ by exchanging the index names. For traceless Hermitian $X,Y$ of dimension three, the linear term of Cayley–Hamilton at $X+tY$ is
$$
X^2Y+XYX+YX^2
=\tfrac32\tau_3(X^2)Y+3\tau_3(XY)X+3\tau_3(X^2Y)I .
$$
Multiply by $Y$ on the right and sum with $X=Y_a$, $Y=Y_b$, and weights $\lambda_a\lambda_b$. The first and third terms on the left each give $4I_i$, and the middle term is $S$. The first term on the right gives $6I_i$, the second gives $3M$, and the last vanishes because $\sum_a\lambda_aY_a^2=2I_i$ and each $Y_b$ is traceless. Thus $S=-2I_i+3M$.

For the second identity, orthogonality of the Choi output blocks gives
$$
81\,\mathbb E_{JK}\bigl([P,Q]^\dagger[P,Q]\bigr)
=\sum_{a,b}\lambda_a\lambda_b[Y_a,Y_b]^\dagger[Y_a,Y_b]
=8I_i-2S.
$$
The last equality expands the commutators and uses $\sum_a\lambda_aY_a^2=2I_i$. Substituting $S$ proves the formula.

Taking normalized trace gives the scalar identities
$$
\tau_{3m^2}(PQPQ)=\frac{\operatorname{Tr}(\Gamma^2)}{27},
\qquad
\|[P,Q]\|_{\tau_{3m^2}}^2=\frac{2\delta}{27}.
$$
Also $\mathbb E_{JK}(PQ)=I_i/9$. The trace of the alternating product is therefore the second moment of the compression $PQP$, with its first moment fixed by $\tau_{3m^2}(PQ)=1/9$.

## Equality and outer dimensions

If $\delta=0$, then $G$ is a rank-two orthogonal projection. The weighted commutator formula shows that its two orthonormal Hermitian directions commute. They span the traceless diagonal plane in a suitable local basis. For the three rank-one diagonal projections $R_a$ in the input basis, $A(R_a)$ and $B(R_a)$ are positive contractions whose normalized trace and squared norm both equal $1/3$. They are therefore projections of rank $m/3$, with the three ranges orthogonal on each outer block since the projections sum to identity. Each normalized conditional state has flat Schmidt values on the corresponding pair of ranges. By block unitaries this makes the state a three-level GHZ state tensored with a maximally entangled state of dimension $m/3$ across the two outer blocks. In particular the commuting case requires $3\mid m$.

If $3\nmid m$, one can also bound $\delta$ away from zero. For any traceless diagonal plane $\mathcal D$ with projector $P_{\mathcal D}$, let $t=2-\operatorname{Tr}(P_{\mathcal D}G)$. If $R_a$ are its basis projections, then
$$
t=3\sum_a\tau_m(A(R_a)-A(R_a)^2)\ge \frac2m.
$$
The equality follows by using $\sqrt3 R_a$ as the orthonormal basis of the full diagonal space. The inequality uses $\operatorname{Tr}A(R_a)=m/3$ and $0\le A(R_a)\le I$. At fixed fractional trace $m/3$, maximizing the sum of squared eigenvalues leaves all but one eigenvalue equal to zero or one. The remaining fractional eigenvalue is $1/3$ or $2/3$, giving an unnormalized defect of at least $2/9$ for each $a$.

To choose a plane for an upper bound on $t$, let $\lambda_1\ge\lambda_2$ be the largest eigenvalues of $G$. In their real Hermitian plane, choose a unit matrix $Z$ with determinant zero, which exists because the determinant is odd on the unit circle. Its traceless spectrum is $\{-\sqrt{3/2},0,\sqrt{3/2}\}$. Let $\mathcal D$ be its traceless eigenbasis diagonal plane. Then $\|[Z,X]\|_{\tau_3}^2\ge(3/2)\|(I-P_{\mathcal D})X\|_{\tau_3}^2$. The weighted commutator sum $6\delta$ is a nonnegative bilinear form on positive operators evaluated at $(G,G)$. Decomposing $G$ as $\lambda_2|Z\rangle\langle Z|$ plus a positive operator shows $6\delta\ge3\lambda_2 t$. Thus $m\delta\ge\lambda_2$.

Let $T=2-\lambda_1-\lambda_2$. The spectral cap and trace two give $\operatorname{Tr}G^2\le\lambda_1+\lambda_2$, hence $T\le\delta$. The sums of the two leading eigenvalue deficits and of the tail eigenvalues both equal $T$, so their squared sums add to at most $2T^2$. It follows that $\delta\ge2T-2T^2$. If $\delta<1/2$, then $T<1/2$ and $\lambda_2\ge1-T\ge(1+\sqrt{1-2\delta})/2$. Consequently $2m\delta-1\ge\sqrt{1-2\delta}$ and squaring gives $\delta\ge(2m-1)/(2m^2)$. This last bound also holds for $\delta\ge1/2$. In these dimensions the squared normalized commutator is therefore at least $(2m-1)/(27m^2)$.

## Application to eleven qutrits

For a hypothetical AME(11,3) state take $m=243$ and $J,K$ five-site sets. In the [archived tripartition normalization](https://github.com/wareshubham/AME-11-3/blob/2bfa72418929f803c3eaeeda47715fe4ba70a024/proofs/three_copy_tripartition_gap.md), the labeled Fourier energy is $e(i,J,K)=3^{-12}\operatorname{Tr}(\Gamma^2)$. Thus
$$
\tau_{3^{11}}(PQPQ)=3^9 e(i,J,K),\qquad
\|[P,Q]\|_{\tau_{3^{11}}}^2=2\cdot 3^9\bigl(3^{-11}-e(i,J,K)\bigr).
$$
The previous strict average Fourier deficit of more than $10^{-40}$ implies that the average squared normalized commutator over these pairs is greater than $39366\cdot10^{-40}$. In particular it gives a quantitative form of the [overlapping-projector noncommutation result](parent-projector-noncommutation.md). Unrestricted existence remains open.

## Exact controls

The registered calculation contracts the physical projectors in rational Eisenstein arithmetic and separately computes the Gram contractions using matrix units. It checks flatness and agreement of both complementary Grams. The rotated block control superposes GHZ states on two orthogonal outer blocks, with a real rotation of cosine $3/5$ on the first two input coordinates of one block. Its local commutator square is anisotropic. [Registration](../experiments/r04k-parent-commutator-energy.manifest.json) · [Exact output](../experiments/r04k-parent-commutator-energy.output.json)

| Control | Gram deficit | Squared normalized commutator |
| --- | ---: | ---: |
| Three-qutrit GHZ | $0$ | $0$ |
| Antisymmetric three-qutrit state | $3/2$ | $1/9$ |
| Three-qutrit Weyl unitary triple $I,X,Z$ | $4/3$ | $8/81$ |
| Two rotated GHZ blocks | $288/625$ | $64/1875$ |

    python -B -S -m experiments.parent_commutator_energy \
      experiments/r04k-parent-commutator-energy.output.json
