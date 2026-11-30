# Density of noncommuting six-site parent projectors

For a hypothetical pure AME(11,3) state, form the graph on the 462 six-site marginal projectors, joining two when their supports meet at exactly one site. At most **159** vertices commute with all six of their neighbors. At least **303 of the 1,386 unordered neighbor pairs** have noncommuting projectors. Equivalently, at least 606 of the 2,772 labeled one-five-five Fourier energies are strictly below their common endpoint. This counts strict deficits, with the separate quantitative bound controlling their average. [Shared-qutrit identity](parent-commutator-energy.md) · [Average deficit](three_copy_fourier_cartan_gap.md)

## Fully commuting cuts and parity stabilizers

Write $P_B=243\rho_B$ for a six-site marginal projection, lifted to all sites as needed. Call $B$ fully saturated when it commutes with each of its six neighbors. The neighbor at $i\in B$ is $B^c\cup\{i\}$. By the shared-qutrit identity and its diagonal endpoint characterization, commuting at that edge makes $P_B$ diagonal on $i$ in some local basis. When all six edges commute, the projection is diagonal in a product basis.

Its diagonal is a zero-one array. For each choice of five coordinates the three entries on the remaining line sum to one, since the five-site marginals are maximally mixed. Thus it is an index-one ternary array of strength five. It is an affine parity equation with all six coefficients nonzero. In fact, view the sixth coordinate as a function of the first five. Its one-coordinate sections are permutations of the three symbols, hence affine with nonzero slope. Two sections across a different coordinate cannot have different slopes, since their graphs would meet and violate the other permutation condition. Each slope is therefore constant. The parity equation gives a product $U_B$ of local order-three phase operators for which $P_B$ is the $+1$ projector and $U_B\psi=\psi$.

Any two such products commute. Their commutator fixes $\psi$ and acts only on their intersection of at most five sites, where the maximally mixed marginal forces it to be identity. This tensor product of local commutators being identity makes every local commutator scalar. Each scalar is a cube root by the determinant. On a site where all the resulting phases are trivial, simultaneous diagonalization puts the local factors in a single Pauli system. If there is a nontrivial phase pair, diagonalize its first member as $Z$. The projective relation makes its second member a cyclic shift, and order three permits a diagonal rephasing to $X$ or $X^{-1}$. Every other factor is a simultaneous eigenoperator of the two adjoint actions, whose joint eigenlines are Weyl monomials. Its order fixes the scalar to a cube root. This puts every product in common Pauli bases at all sites. [Endpoint stabilizer reduction](https://github.com/wareshubham/AME-11-3/blob/286147f5694a76c71595bcbf68fdc59733dedced/proofs/three_copy_tripartition_saturation.md)

Let $G$ be the $\mathbb F_3$ label span of the resulting stabilizer group, with rank $d$. It is isotropic and its operators fix $\psi$. Its labels have no nonzero word of weight at most five, by maximal mixing. It has $d\le8$ by the exact exclusion of Clifford encodings with nine fixed stabilizer ancillas. For a set $D$ of size $k$, let $s_D$ be the shortened rank, the dimension of labels of $G$ supported in $D$. For $k\ge6$,
$$
s_D\le 2k-11.
$$
Indeed, the local fixed projector for the shortened group has rank $3^{k-s_D}$ and contains the support of $\rho_D$, whose rank is $3^{11-k}$. For $k\le5$ the shortened rank is zero. [Two-logical-qutrit exclusion](two_logical_qutrits_joint_caps.md)

Conversely, if a group label has weight six on $B$, its actual Pauli $U$ fixes $\psi$ and its $+1$ projector has rank 243 on $B$. Therefore that projector is $P_B$. Invariance under $U$ also implies that the marginal on each neighbor $B'=B^c\cup\{i\}$ is invariant under the local factor $U_i$ after tracing the other factors of $U$. Hence $P_B$ and $P_{B'}$ commute. Fully saturated supports are thus exactly the weight-six supports of $G$. Each support has just two nonzero labels, since its shortened space has dimension one.

## Counting by shortening

Consider a shortened label space on $n$ sites of rank $r$ and let $T(n,r)$ bound its number of distinct weight-six supports. Write
$$
c_n=\max(0,\min(8,2n-11)).
$$
Every restriction to $k$ sites satisfies the shortened rank cap $c_k$. The general upper bounds on $T(n,r)$ are $\binom n6$ and $(3^r-1)/2$, and $T(6,1)=1$.

For full support on $n>6$ sites, let $m$ be the number of sites where the code projection has rank one. All other sites have projection rank two. Deleting any $\ell$ of the rank-one sites reduces dimension by at most $\ell$, so $r-\ell\le c_{n-\ell}$ for every $\ell\le m$. There is a further bound when $n-r=5$ and $r\ge3$. In that case any $r$ of the rank-one coordinate functionals are independent, since otherwise a nonzero word would remain on at most five sites. If there were $r+2$ such functionals, choose $r$ as a basis. The other two have all their coordinates nonzero, by independence with every $r-1$ of the basis vectors. Their coordinatewise ratios lie in $\{1,-1\}$, and two ratios must agree. Subtracting a multiple then gives a vector spanned by the other $r-2$ basis directions, contradicting independence of those $r$ chosen functionals. Thus $m\le r+1$ in these cases.

For each allowed $m$, sum the counts of weight-six supports over all $n$ single-site shortenings. Each such support appears $n-6$ times. The resulting bound for full support is
$$
T(n,r)\le
\max_m\left\lfloor
\frac{m\,T(n-1,r-1)+(n-m)\,T(n-1,r-2)}{n-6}
\right\rfloor .
$$
An inactive site instead uses $T(n-1,r)$ and is possible only if $r\le c_{n-1}$. In rank one, full support with $n>6$ has no weight-six word. These rules and the rank caps suffice for the finite recurrence. For example, the special rank-one cap at $(n,r)=(8,3)$ gives $T(8,3)\le10$, and at $(9,4)$ it gives $T(9,4)\le22$. The subsequent bounds are $T(10,6)\le64$, $T(10,7)\le95$, and $T(10,8)\le142$. For full support at $n=11,r=8$, at most three sites have projection rank one, giving
$$
5T(11,8)\ \le\ 3\cdot95+8\cdot64=797
$$
in the full-support case. Thus $T(11,8)\le159$ including inactive sites. The maximum for ranks at most seven is 114 from the same recurrence. [Exact recurrence and verifier](../experiments/verify_fourier_endpoint_density.py)

## A cut with five commuting neighbors has six

Suppose five edges at $B$ commute. Then $P_B$ is diagonal on the corresponding five sites, in their product basis. For each fixed string $x$ on those sites, its block on the remaining qutrit is a rank-one projection $|v_x\rangle\langle v_x|$. This follows from idempotence and the unit trace of each block. For every axis line in the five-dimensional array of $x$ values, the three corresponding rays are orthogonal and span the qutrit, because tracing that basis site gives identity.

For any two coordinate directions, the resulting $3$-by-$3$ array of rays has orthonormal rows and columns. Such an array uses a single basis. To see this, put the first row in the basis $e_0,e_1,e_2$. A second-row vector in column $j$ has zero component along $e_j$. If the vector in column zero had both remaining components nonzero, orthogonality within that row would force its column-one and column-two neighbors both to lie on $e_0$. That is impossible, and the same reasoning applies at every column. Thus the second row consists of basis rays, and the last row is forced by the columns. Now take lines parallel to one coordinate axis in the five-dimensional array. Adjacent parallel lines share such a two-dimensional slice and hence the same basis of rays. Connectivity of the parallel-line labels gives a single basis for the remaining qutrit, making $P_B$ fully product diagonal. By the parity argument its sixth edge commutes as well.

Consequently each of the at least $462-159=303$ nonsaturated vertices has at least two noncommuting edges. Counting each unordered edge twice proves the stated lower bound of 303.

## Exact weight-enumerator relaxation

The registered linear screen provides a separate bound. Let $A_w$ and $B_w$ count weight-$w$ words of $G$ and its symplectic dual, respectively. The alphabet-nine MacWilliams transform gives $B$ from $A$. The ternary linear embedding $(a,b)\mapsto(a,b,a+b,a-b)$ at each site sends $G$ to a length-44 linear code with weights $3w$, giving a second nonnegative dual enumerator.

The pure-state Weyl weight sums of $\psi$ follow by inverting $3^t\operatorname{Tr}(\rho_T^2)=3^{\max(0,2t-11)}$. They upper-bound $A_w$, since every stabilizer expectation has modulus one, and lower-bound $B_w$, since every nonzero Weyl expectation belongs to the centralizer and has modulus at most one. Averaging the shortening upper and lower bounds contributes further linear rows.

For the mixed shadows, let $\tau$ be the normalized group projector, of rank $D=3^{11-d}$. The marginal overlaps $\operatorname{Tr}(\rho_T^\psi\tau_T)$ and $\operatorname{Tr}(\tau_T^2)$ both equal $3^{-|T|}|G_T|$, by the Weyl basis and stabilization. Swap-projector positivity for $\tau\otimes\tau$ and $\rho^\psi\otimes(D\tau-\rho^\psi)$ supplies linear self and cross shadow inequalities. The latter second factor is positive because $\psi$ lies in the group code.

Finally, centralizer Weyls whose pairwise distances are at most five give orthogonal vectors $W\psi$ in the $D$-dimensional group code. For an arbitrary core of $h$ sites and at most $(5-h)/2$ occupied sites outside, pairwise distance is at most five for $h=1,3,5$. Averaging these three orthogonality counts over the core choices gives the additional linear rows on $B$.

The exact primal and dual certificates give support caps $1,4,13,40,81,97,142,213$ for ranks one through eight. The shortening recurrence improves the global cap. The relaxation optima describe feasible enumerator rows, and the unrestricted state existence question remains open. [Registered run](../experiments/r04m-fourier-endpoint-density.manifest.json) · [Exact primal and dual data](../experiments/r04m-fourier-endpoint-density.output.json)

    python -B -S experiments/verify_fourier_endpoint_density.py \
      experiments/r04m-fourier-endpoint-density.output.json
