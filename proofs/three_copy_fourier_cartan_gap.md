# A sharper gap below the one-five-five Fourier endpoint

For every normalized pure AME(11,3) state, its site-averaged one-five-five Fourier energy satisfies

$$
e_{1,5,5}<3^{-11}-2\cdot10^{-16}.
$$

The result uses the published length-eleven stabilizer-code exclusion. Compared with the earlier explicit $10^{-40}$ gap, the improvement comes from controlling dephasing in Hilbert–Schmidt norm and using the product structure of the local commutators in the Pauli rounding. [Earlier Fourier gap](https://github.com/wareshubham/AME-11-3/blob/2bfa72418929f803c3eaeeda47715fe4ba70a024/proofs/three_copy_tripartition_gap.md) · [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

## Direct rounding of the six-site supports

Use the [shared-qutrit commutator notation](parent-commutator-energy.md). For each labeled partition into $i,J,K$ of sizes $1,5,5$, the common Gram on traceless matrices is $G_{i,J,K}$ and its deficit is
$$
\delta(i,J,K)=2-\operatorname{Tr}(G_{i,J,K}^2)=3^{12}\bigl(3^{-11}-e(i,J,K)\bigr).
$$
It is nonnegative. Let $D$ be the sum over the 2,772 ordered partitions. Suppose the claimed gap fails. Then $D\le 2772\cdot3^{12}\cdot2\cdot10^{-16}$.

Fix a six-set $B$ and write $P_B=243\rho_B$. For $i\in B$ choose $J=B\setminus\{i\}$ and $K=B^c$. Denote the corresponding deficit by $\delta_{B,i}$. The shared-qutrit identity gives a traceless diagonal plane at the input with loss
$$
t_{B,i}=2-\operatorname{Tr}(\Pi_{\mathcal D}G_{i,J,K})
\le \frac{2\delta_{B,i}}{1-\delta_{B,i}} .
$$
Here $\Pi_{\mathcal D}$ is the operator-space projection onto the plane. In brief, choose a determinant-zero unit Hermitian matrix in the real plane of the two leading Gram eigenvectors. Its distinct eigenvalues have minimum gap $\sqrt{3/2}$ in normalized trace. The weighted commutator square of the Gram equals $6\delta_{B,i}$ and is at least three times the second Gram eigenvalue times $t_{B,i}$. That eigenvalue is at least $1-\delta_{B,i}$. These are the same diagonal-plane estimates used in the [commutator proof](parent-commutator-energy.md#equality-and-outer-dimensions).

Let $\mathcal D_i$ be dephasing on $i$ in the transposed physical basis of this plane, and let $\mathcal D_B$ be their product over $i\in B$. The Choi expansion and its diagonal Gram in an eigenbasis give
$$
\|P_B-\mathcal D_i(P_B)\|_{\tau}^2=\tfrac19 t_{B,i}.
$$
The dephasing maps on distinct sites commute as orthogonal projections in operator Hilbert space. Thus the squared loss of their product is at most the sum of the individual squared losses. For $p_x=\langle x|P_B|x\rangle$ in the product basis, idempotence of $P_B$ gives
$$
V_B:=\sum_x p_x(1-p_x)
=\|P_B-\mathcal D_B(P_B)\|_{\rm F}^2
\le81\sum_{i\in B}t_{B,i}.
$$
The norm $\|\cdot\|_{\rm F}$ is unnormalized here, with dimension $3^6$. Summing the losses over all $B,i$ gives at most $2D/(1-D)$. The registered comparisons imply $V_B<1/2$ for every $B$.

Every axis line of three entries sums to one, since the five-site marginals are maximally mixed. If none of its entries exceeded $1/2$, the line would contribute at least $1/2$ to $V_B$. Two entries cannot exceed $1/2$ on a line. Hence the entries greater than $1/2$ form an index-one ternary array of strength five. It is an affine parity support. To see this, solve for one coordinate as a function of the other five. Each one-coordinate section is a permutation of $\mathbb F_3$, so it is affine with nonzero slope. In any two-coordinate section, two rows with distinct slopes would agree in one column, violating the permutation property. Thus each slope is independent of every other coordinate. All six coefficients of the parity equation are nonzero.

There are 243 entries greater than $1/2$ and $\sum_x p_x=243$. Therefore the sum of the smaller entries equals the sum of $1-p_x$ over the larger ones. Each part contributes at least half this common sum to $V_B$. The total probability outside the parity support is at most $V_B/243$. Let $U_B$ be the product of local order-three phase operators for the parity equation, including its constant phase. Its squared error is three times that probability. Writing $\epsilon_B=\|(U_B-I)\psi\|$ and $E^2=\sum_B\epsilon_B^2$, we obtain
$$
\epsilon_B^2\le\sum_{i\in B}t_{B,i},\qquad
E^2\le\frac{2D}{1-D}<\frac{1}{1250^2}.
$$

## Local projective commutation and Pauli rounding

For distinct six-sets $B,C$, their unitary commutator is supported on the overlap, which has at most five sites. The norm of its difference from identity on $\psi$ is at most $2s$, with $s=\epsilon_B+\epsilon_C\le\sqrt2 E$, by telescoping the four actions. By maximal mixing this is its normalized Hilbert–Schmidt norm on the overlap. For a unitary $L$ on the overlap, $\|L-I\|_\tau^2=2(1-\operatorname{Re}\tau(L))$. Thus the normalized trace of the commutator has real part at least $1-2s^2>0$.

The commutator is a tensor product of local commutators of determinant one. Their normalized traces multiply, and each has modulus at most one. Every factor $L_i$ therefore has $|\tau_3(L_i)|\ge1-2s^2$. Let $z=\tau_3(L_i)/|\tau_3(L_i)|$. Then $b=\|L_i-zI\|_{\tau_3}\le2s$. Write the three eigenvalues of $L_i$ as $z\exp(\mathrm i\theta_j)$ using principal angles. Each eigenvalue is within $\sqrt3 b<1/2$ of $z$. The chord-to-angle bound on this interval is $|\theta_j|\le(4/\sqrt{15})|e^{\mathrm i\theta_j}-1|$, by the derivative of arcsine on $[0,1/4]$. Write $\bar\theta$ for the mean of the three angles. The phase $z\exp(\mathrm i\bar\theta)$ is an exact cube root since $\det L_i=1$, and
$$
\max_j|\theta_j-\bar\theta|
\le\sqrt{2/3}\,\|\theta\|_2
\le\sqrt{32/15}\,b<\tfrac32 b.
$$
Thus each pair of local factors $V,W$ at one site obeys $\|VW-\omega^qWV\|<\mu=1/290$ in operator norm for some $q\in\mathbb F_3$, using $3s\le3\sqrt2 E$. Each original local factor has the three distinct cube roots as its spectrum.

The local factors can all be rounded in a common basis at the site. If every pair has phase zero, take one factor as the standard phase $Z$ and use its eigenbasis. The off-diagonal Frobenius norm of each $W$ is at most $\mu$ from its commutation with $Z$, whose distinct eigenvalues are separated by $\sqrt3$. Each diagonal entry is within $\mu$ of a cube root by testing its residual on the coordinate vector and using normality of $W$. The rounded diagonal is within $2\mu$ in operator norm and has all three distinct roots, since a missing root would force distance at least $\sqrt3$ by the same spectral test.

If some pair has nonzero phase, take that pair as $Z,V$ with $Z$ in standard diagonal form. Retaining the indicated cyclic shift entries of $V$ costs at most $\mu$ in Frobenius norm. Normalizing their moduli to one costs at most another $\mu$ in operator norm, by the singular-value bound for a matrix within $\mu$ of a unitary. The resulting unitary shift has scalar cube and is within $2\mu$ of $V$. One of its eigenvalues is within $2\mu$ of a cube root. Multiplying the shift by the ratio of that root to the eigenvalue repairs its cube and costs at most $2\mu$. A diagonal rephasing preserving $Z$ makes this exact shift $X$ or $X^{-1}$, within $4\mu$ of the original $V$.

For any other $W$, the adjoint phase errors against these exact $Z,X$ generators are bounded by $\mu,9\mu$. The commuting adjoint actions have joint eigenspaces that are the Weyl lines, and their eigenvalue gaps are $\sqrt3$. Orthogonal projection onto the specified joint line $cM$ therefore removes at most $\sqrt{82}\mu$ in Frobenius norm. Since $\|W\|_\tau=\|M\|_\tau=1$, repairing the modulus of $c$ costs at most $(82/3)\mu^2$. The result, a scalar unitary times the Weyl $M$, is within $9.5\mu$ of $W$ in operator norm. Testing any of its eigenvectors against the normal $W$ shows one eigenvalue within $9.5\mu$ of a cube root. Because $M^3=I$, this rounds its scalar to a cube root at the same cost. The final Weyl is within $19\mu$ of $W$ and is nonidentity up to phase, since a scalar is at distance at least $\sqrt3$ from a unitary with the three distinct cube roots.

Use these common local bases at all sites. Rounding each six-factor $U_B$ and keeping its constant phase gives a Pauli $S_B$ on exactly $B$ with
$$
\|(S_B-I)\psi\|\le E+114\mu<\xi=\tfrac25.
$$

## Contradiction from the shortened stabilizer spaces

All the $S_B$ commute. Their commutators are scalar cube roots, each within $4\xi<\sqrt3$ of identity on $\psi$. Pick a symplectically independent set of labels generating their span. There are at most eleven. For the common $+1$ projector $\Pi$ of the chosen Paulis, the commuting-projector union bound gives
$$
\langle\psi|\Pi|\psi\rangle\ge1-11\xi^2/3=31/75>1/3.
$$
Each individual failure probability is at most $\xi^2/3$ because the two other cube roots are at squared distance three from one. Every $S_B$ belongs to the group of the chosen operators with its actual phase. A nontrivial phase discrepancy on the range of $\Pi$ would give squared error at least $3\langle\Pi\rangle>\xi^2$.

For a $k$-site set $D'$ with $k\ge6$, let $s_{D'}$ be the rank of the group's symplectic labels supported in $D'$. Its corresponding local fixed projector has rank $3^{k-s_{D'}}$, and its expectation is at least $\langle\Pi\rangle$. The largest eigenvalue of $\rho_{D'}$ is $3^{-(11-k)}$. Thus $3^{2k-11-s_{D'}}>1/3$, which implies $s_{D'}\le2k-11$. Every six-set contributes a label supported exactly there, giving equality at $k=6$. The seven distinct lines in any seven-set force dimension at least three, since a two-dimensional space over $\mathbb F_3$ has only four lines. At each larger $k$, take two distinct $(k-1)$-subsets of $D'$ and add their shortened spaces. Their intersection is the shortened space on the common $(k-2)$-subset. The dimension lower bound is $2(2k-13)-(2k-15)=2k-11$, so equality propagates up to eleven sites.

This is a maximal isotropic label group. The published length-eleven distance exclusion forces a nonidentity label of weight at most five. Its $+1$ projector contains $\Pi$, but has expectation exactly $1/3$ on $\psi$ by maximal mixing on its support. This contradiction proves the claimed gap. [Length-eleven distance exclusion](https://arxiv.org/pdf/1106.2428#page=7)

The [exact commutator identity](parent-commutator-energy.md#application-to-eleven-qutrits) now gives average squared normalized commutator strictly greater than $7.8732\cdot10^{-12}$. The archived rational count-law witness with deficit $1/181398528$ still satisfies the stronger scalar inequality. Unrestricted AME(11,3) existence remains open. [Archived exact replacement law](https://github.com/wareshubham/AME-11-3/blob/2bfa72418929f803c3eaeeda47715fe4ba70a024/proofs/three_copy_tripartition_gap.md#exact-count-law-trial)

The registered arithmetic verifies the constant comparisons and all 12 two-coordinate ternary permutation squares. [Registration](../experiments/r04l-fourier-cartan-gap.manifest.json) · [Exact output](../experiments/r04l-fourier-cartan-gap.output.json)

    python -B -S experiments/fourier_cartan_gap.py \
      experiments/r04l-fourier-cartan-gap.output.json
