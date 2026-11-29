# Joint Fourier degrees on a three-qutrit complement

For a hypothetical pure AME(11,3) state, prescribe trivial labels on eight sites \(S\) and resolve the individual fine labels on the three-site complement \(T\). The [two-site Fourier method](three_copy_two_site_fourier.md) leaves two interacting degrees here. Their averaged squared norms are constrained by rational scalar and \(2\times2\) positive semidefinite Gram blocks.

## Fourier coefficients on a parity class

Let \(r\) be the set of antisymmetric swap labels on \(S\). For a specified outside triple, let \(Z_r\) be the projection of \(M_r\) into its operator space. Suppose the triple has at least one nontrivial label. The fixed ket and bra parities on \(T\) must agree with each other and determine \((-1)^{|r|}=b\). By maximal mixing of \(T\cup J\) for \(|J|\le2\), all Fourier coefficients of \(Z_r\) in degrees zero through two vanish. In fact the corresponding coefficients of \(M_r\) are multiples of the parity identity, which lies in products of trivial label spaces.

On a parity class of eight sites, characters indexed by sets and their complements differ by the sign \(b\). Characters of sizes zero through three and one representative of each complementary pair of four-subsets form a basis. Therefore \(Z_r\) has degree-three and degree-four coefficients. We use all four-subsets and put half of each representative coefficient in both equivalent positions, with sign \(b\) at the complementary position. If \(c_a\) records \(8-a\) trivial symmetric labels, \(a\) trivial antisymmetric labels and the outside triple, the averaged squared norm is
\[
 f_a=\frac{6^{8-a}3^a}{\binom{11}{c_a}}w_{c_a}.
\]
The even parity has five observations and the odd parity has four. There are 75 distinct outside label triples after site interchange and the removal of all-trivial triples and previously forbidden triples with two trivial labels and one adjoint.

## The invariant Gram blocks

Let \(V_3,V_4\) be coordinate spaces on the three- and four-subsets of eight sites. The incidence matrix \(U:V_3\to V_4\) has entry one for containment. The matrix \(U^TU\) has diagonal entries five and off-diagonal entries one when the three-subsets intersect in two sites, so it equals five times the identity plus the Johnson adjacency matrix. The exact matrix check in the experiment verifies its annihilator with distinct roots \(20,12,6,2\). Its spectral projectors \(Q_j\) in that order are the products of the other three shifted factors divided by the corresponding eigenvalue differences.

If the associated eigenvalue is \(\nu_j\), the operator \(UQ_jU^T/\nu_j\) is an orthogonal projector on \(V_4\). The check verifies that complementation on four-subsets acts there by \((-1)^j\). The residual projector on \(V_4\) is nonzero and has complement sign \(+1\). The four projectors on \(V_3\) span the invariant square matrices on that level, since their entries can depend only on the four possible intersection sizes. The same argument gives five projectors on \(V_4\). Between levels, the four nonzero intertwiners \(UQ_j\) are independent and span the four-dimensional space of invariant rectangular matrices.

After averaging over site permutations, the Fourier-coefficient Gram matrix belongs to this algebra. Its real part suffices for real character vectors and is positive semidefinite. On a matched pair of levels the Gram block is
\[
 \begin{pmatrix}
 xQ_j & yQ_jU^T\\
 yUQ_j & zUQ_jU^T
 \end{pmatrix}
\]
for real \(x,y,z\) with \(x,z\ge0\) and \(xz\ge y^2\). This follows by identifying the two copies of the range of \(Q_j\) through \(U\), whose restriction is injective. When \((-1)^j\ne b\) only the degree-three scalar block survives. The residual degree-four scalar block appears only for even parity. These blocks span the permissible Gram algebra, so their joint cone gives an exact characterization of averaged squared norms for this Fourier restriction.

Let \(u_a\) and \(v_a\) be the real character vectors on the two levels, evaluated at any word of weight \(a\). Each matched block contributes
\[
 x\,u_a^TQ_ju_a+2y\,u_a^TQ_jU^Tv_a+z\,v_a^TUQ_jU^Tv_a
\]
to \(f_a\). An unmatched block contributes its scalar times the corresponding squared projection length. These rational tables give the cone in observation coordinates.

## Exact rational inner and outer tests

The search uses a finite cone contained in the observation cone. Each unmatched block supplies its scalar ray. For each matched block, use the images of the rank-one matrices formed from the eight registered integer vectors \((1,0),(0,1),(1,\pm1),(2,\pm1),(1,\pm2)\). Every nonnegative combination of these rays is a rational positive semidefinite Gram certificate when the combination coefficients are rational.

The inner cone is full dimensional in each parity and has no lines, since each ray has nonnegative coordinates. Enumerate every set of \(d-1\) rays in observation dimension \(d\). Its signed cofactors yield a candidate facet normal. Orient and retain the normal if it is nonnegative on all rays. This is the complete facet enumeration because a facet contains \(d-1\) independent rays. Thus passing the exact inner inequalities certifies membership in the full Gram cone.

For the archived-law audit, there is also an exact outer test. A linear normal \(n\) is nonnegative on the full Gram cone if its pairings with all unmatched scalar rays are nonnegative and its pairing with each matched block has coefficients \(A,B,C\) satisfying
\[
 A,C\ge0,\qquad 4AC\ge B^2.
\]
These are the positive semidefinite conditions for \(\left(\begin{smallmatrix}A&B/2\\B/2&C\end{smallmatrix}\right)\). The code shifts each inner normal in the all-ones direction and uses 20 rational bisection steps, then checks this dual criterion exactly. These outer inequalities can reject an archived law on the full cone. An inner-only violation documents failure of the chosen finite ray cone.

## Replay

The [experiment](../experiments/three_copy_three_site_fourier.py) adds the inner facets to the earlier count model. The solver proposes support and active rows, after which the rational replay checks all affine equations and inequalities.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_three_site_fourier.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04o-two-site-fourier.output.json \
      --verify experiments/r04p-three-site-fourier.output.json

## Exact result

The even and odd constructions give 18 and 16 primitive rays with 10 and 6 inner facets, respectively. Across all 75 label triples this gives 610 inner inequalities and 610 corresponding outer audit inequalities. The previous rational law fails 20 inner inequalities and five exact outer inequalities. The latter reject its compatibility with the full Gram cone.

The bounded re-fit gives an exact basis with 1,360 mass columns and 38 active larger-site inequalities. The replacement passes all earlier count constraints and all 610 inner inequalities. An independent replay constructs rational ray decompositions for all 75 label triples. It also verifies positivity of each outer normal by building its full 126-dimensional symmetric character matrix and checking the characteristic polynomial of its negative. The replacement remains feasible for the fixed archived witness. Unrestricted AME(11,3) remains open. [Rational basis certificate](../experiments/r04p-three-site-fourier.output.json) · [Experiment and replay log](../results/experiments.jsonl)
