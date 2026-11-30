# Ground space and six-site marginal fiber of a hypothetical AME(11,3)

Let $\psi$ be a normalized pure AME(11,3) state. For each six-site set $D$, write $Q_D=243\,\rho_D^\psi\otimes I_{D^c}$. These are projections by the flat Schmidt spectrum across each cut. Write $H=462^{-1}\sum_D(I-Q_D)$ and $\mathcal G=\ker H$.

The space $\mathcal G$ has a canonical commutative unital matrix algebra structure. It has an orthonormal sector basis $\psi_1,\ldots,\psi_m$ and positive integer ranks $r_1,\ldots,r_m$ summing to 243. Every five-site set distinguishes the sectors perfectly, with rank $r_j$ for the support of sector $j$. Each $r_j\ge2$, so $m\le121$. A density operator has the six-site marginals of $\psi$ exactly when it is supported on $\mathcal G$ with diagonal $r_j/243$ in this basis. The smallest positive eigenvalue of the normalized $H$ satisfies $\Delta<1080/2167<1/2$, regardless of the ground-space dimension. [Parent projector twirl](parent-projector-weyl-twirl.md)

## A commutative algebra from disjoint five-sets

Let $C$ be a five-site set. The range of $Q_{C^c}$ is the image of the map $A\mapsto A_C\psi$ from matrices on $C$, by the Schmidt decomposition. This map is an isometry under the normalized Hilbert–Schmidt inner product on matrices, since $\rho_C^\psi=I_C/243$. Thus any $u\in\mathcal G$ has a unique representative $A_C(u)$ on every five-set. The ground space is the intersection of these images.

For $u,v\in\mathcal G$, let $w_C(u,v)=A_C(u)A_C(v)\psi$. If $C$ and $C'$ are disjoint, then
$$
w_C(u,v)=A_C(u)A_{C'}(v)\psi
        =A_{C'}(v)A_C(u)\psi=w_{C'}(v,u).
$$
The disjointness graph on the five-sets is connected. Two sets differing at one site have a common disjoint five-set, namely the complement of their union. Single replacements connect arbitrary five-sets. The disjointness graph contains an odd cycle. Label the sites by $\mathbb Z/11$ and use the intervals $\{a,a+1,\ldots,a+4\}$ with starts $a=0,5,10,\ldots$ modulo eleven. Consecutive intervals are disjoint, and the sequence closes after eleven steps. Following this cycle gives $w_C(u,v)=w_C(v,u)$ at a vertex, and connectivity gives that equality at every vertex. The vector is consequently independent of $C$ and belongs to every image. It defines a commutative product on $\mathcal G$.

The adjoint also agrees across disjoint five-sets. The two adjoint vectors $A_C(u)^\dagger\psi$ and $A_{C'}(u)^\dagger\psi$ have norm $\|u\|$ by the maximally mixed marginals. Their inner product is
$$
\langle\psi|A_C(u) A_{C'}(u)^\dagger|\psi\rangle
=\langle A_{C'}(u)\psi,A_C(u)\psi\rangle
=\|u\|^2.
$$
They are equal, so connectivity gives a common adjoint vector in $\mathcal G$. Each $A_C$ is now a faithful unital $\ast$-representation. The unit is $\psi$, and associativity follows from matrix multiplication in any representation.

## Sectors and the marginal fiber

A finite-dimensional commutative unital $\ast$-subalgebra of matrices is diagonalizable. Let its minimal projections act on $C$ as the mutually orthogonal nonzero projections $E_C^j$. They sum to $I_C$. Set $\xi_j=E_C^j\psi$, independent of $C$. Then
$$
p_j=\|\xi_j\|^2=\frac{\operatorname{Tr}(E_C^j)}{243}=\frac{r_j}{243},
\qquad
\psi=\sum_j\sqrt{p_j}\,\psi_j,\qquad
\psi_j=\xi_j/\sqrt{p_j}.
$$
The vectors $\psi_j$ are an orthonormal basis for $\mathcal G$, and the marginal of $\psi_j$ on $C$ is $E_C^j/r_j$. In particular the ranks are independent of $C$ and the sector is perfectly readable on every five-set.

On a six-site cut $D$, tracing out $D^c$ kills the cross terms $|\psi_j\rangle\langle\psi_k|$ for $j\ne k$, by the orthogonal readout projections on $D^c$. The surviving sector marginals on $D$ have pairwise orthogonal supports, since a five-set inside $D$ already reads the sector. If a density operator has the six-site marginals of $\psi$, it has zero parent energy and is supported on $\mathcal G$. Its six-site marginal is then obtained by mixing the sector marginals with its diagonal weights, and their orthogonal supports force those weights to be $p_j$. Conversely any positive matrix on $\mathcal G$ with diagonal $p_j$ gives exactly the prescribed marginals. The pure members are precisely the vectors
$$
\sum_j e^{\mathrm i\theta_j}\sqrt{p_j}\,\psi_j
$$
up to common phase. They all retain the AME property. The six-site marginals determine $\psi$ uniquely among density operators exactly when $m=1$.

## Rank-one sectors are impossible

If $r_j=1$, then $\psi_j$ is a product across each five-site cut. For any site $i$, take two five-sets intersecting in just $i$. The product structure across the first cut makes the other five-site marginal a tensor product between $i$ and the other four sites in that set. Its rank one forces the $i$ marginal to have rank one. Applying this to every site makes $\psi_j$ a product vector.

Measure the local projectors onto the eleven factors of this product vector on the dephased state $\sum_k p_k|\psi_k\rangle\langle\psi_k|$, which shares all six-site marginals. In sector $j$, all eleven tests hit. In other sectors, no five tests can hit jointly, because on every five-set their product is the projection $E_C^j$. If $L$ is the number of hits, this gives
$$
\mathbb E\binom L4\le \frac{\binom{11}{4}}{243}+\frac{242}{243}
=\frac{572}{243}.
$$
However, the four-site marginals are maximally mixed, which gives $\mathbb E\binom L4=\binom{11}{4}/3^4=990/243$. This contradiction gives $r_j\ge2$ and therefore $m\le121$.

## Upper bound on the positive gap

Use the 88 trial vectors obtained by applying each nonidentity Weyl on one site to $\psi$. They are normalized. For fixed $D$ and a site in $D$, the average of all nine local Weyl conjugates of $Q_D$ is $I/3$. The sum of the nine trial energies against $I-Q_D$ is therefore six, with zero contribution from the identity. A site outside $D$ contributes zero. Averaging over the 462 parent terms shows the sum of energies of the 88 trials is 36.

Let $\Pi_{\mathcal G}$ project onto the ground space. A one-site Weyl has zero matrix elements between distinct sectors, since a disjoint five-set reads the label. Thus $\langle\psi_j|W_i|\psi\rangle=\sqrt{p_j}\langle\psi_j|W_i|\psi_j\rangle$. Weyl Parseval on one qutrit gives a summed squared ground component on the 88 trials of
$$
\sum_{i,W\ne I}\|\Pi_{\mathcal G}W_i\psi\|^2
=3\sum_j p_j\sum_i\operatorname{Tr}[(\rho_i^{\psi_j})^2]-11.
$$
For $U_j=\sum_i(1-\operatorname{Tr}[(\rho_i^{\psi_j})^2])$, the squared norm sum outside the ground space is $66+3\sum_j p_jU_j$. Since $H\ge\Delta(I-\Pi_{\mathcal G})$, the positive gap is at most $36/(66+3\sum_j p_jU_j)$.

## Impurity of a sector

Fix a sector of rank $r\ge2$. Measure on each site the projection onto a largest-eigenvalue vector of its single-site marginal and let $q_i$ be the miss probability. The probability of no misses on any five-set is at most $1/r\le1/2$, since the five-site sector marginal is a rank-$r$ projection divided by $r$. The union bound gives $\sum_{i\in C}q_i\ge1/2$ for every five-set $C$. With $K$ the total misses, the same bound averaged over five-sets is $\mathbb E[\binom{11-K}{5}/462]\le1/2$. For integer $0\le K\le11$, the ratio in this expectation is at least $(9-3K)/11$. Consequently $\sum_i q_i=\mathbb E K\ge7/6$.

If $q_i\le1/2$, the local impurity is at least $2q_i(1-q_i)$ by bounding the sum of squares of the remaining eigenvalues by $q_i^2$. If $q_i>1/2$ the local purity is bounded above by the largest eigenvalue $1-q_i$, so the impurity is greater than $1/2$. For this second case set the largest $q_i$ aside and clamp the ten others at $1/2$. The smallest-five constraint still holds, and their total impurity is no smaller than the sum of $2q_i(1-q_i)$ after clamping.

In the all-small case order the eleven $q_i$ and use their nonnegative increments, including the last increment up to $1/2$. The increments sum to $1/2$ and have two linear constraints, the smallest-five and total sums. The impurity lower bound is concave in the increments, so its minimum occurs at a vertex. Each vertex uses at most three positive increments, since a larger support would allow variation within the simplex and its at most two tight cuts. Exact rational enumeration gives 43 vertices and minimum $187/90$, uniquely at ten rates of $1/10$ and one of $1/6$. The ten-site clamped case has 29 vertices and minimum $9/5$ before adding the impurity of at least $1/2$ at the set-aside site. An independent calculation clips the simplex twice by taking intersections of all crossing segments. The retained points include every extreme point, so this also proves the same minimum and minimizer. [Registered data](../experiments/r04i-parent-ground-gap.manifest.json) · [Exact minima](../experiments/r04i-parent-ground-gap.output.json) · [Independent verifier](../experiments/verify_parent_ground_gap.py)

Equality in the eleven-site bound would force the minimizing rates. The average five-site all-hit probability would then be exactly $1/2$ by the affine bound, so $r=2$ and every five-set has all-hit probability $1/2$. Each five-set within the first ten rates saturates the union bound, so no two of the first ten sites miss together. Their expected total number of misses is one. Exactly one of them therefore misses. Equality in the local impurity bounds also puts the missed amplitude at each of these sites in a single local direction. Write the resulting pure sector state as $\sum_{i=1}^{10}|e_i\rangle|\eta_i\rangle$, where the first-ten product word $e_i$ misses only at $i$ and $\eta_i$ is a nonzero vector on site eleven.

A five-set in the first ten has an all-hit block of weight $1/2$ and a one-miss block with Gram matrix of the five corresponding $\eta_i$. Its rank two forces that Gram matrix to have rank one. Every pair of first-ten sites belongs to such a set, so all $\eta_i$ are proportional. The eleventh site would then be pure, contrary to its miss rate $1/6$. Hence every sector has $U_j>187/90$, and the positive gap satisfies
$$
\Delta<\frac{36}{66+3(187/90)}=\frac{1080}{2167}<\frac12.
$$
Ground-state uniqueness and unrestricted AME(11,3) existence remain open.

Run the exact calculations from the repository root.

    python -B -S experiments/parent_ground_gap.py experiments/r04i-parent-ground-gap.output.json
    python -B -S experiments/verify_parent_ground_gap.py experiments/r04i-parent-ground-gap.output.json
