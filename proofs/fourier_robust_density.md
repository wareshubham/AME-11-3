# A quantitative density bound for overlapping parent projectors

For any hypothetical pure AME(11,3) state, at least **303 of the 1,386 unordered pairs** of six-site projectors sharing one qutrit have squared normalized Hilbert–Schmidt commutator above
$$
\frac{2}{125423842527}.
$$
The corresponding labeled Gram deficits satisfy $\delta>\eta$, where $\eta=1/4645327501$. The result combines [Cartan dephasing and local Pauli rounding](three_copy_fourier_cartan_gap.md), the [rank-nine fidelity bound](rank-nine-overlap.md#sharper-sector-bound), and the [shortening count](fourier_endpoint_density.md).

## Approximate parity from five small deficits

Use the [one-overlap Gram deficit](parent-commutator-energy.md#application-to-eleven-qutrits). Suppose that a six-site projector $P_B=243\rho_B$ has at least five incident deficits at most $\eta$. Choose those five sites, and dephase in the five local bases supplied by the Cartan argument. The resulting operator is block diagonal, with a positive contraction $Q_x$ on the sixth site for each of the 243 strings $x$ on the five dephased sites. Each $Q_x$ has trace one, and for each axis line in the strings the three blocks sum to identity, by the five-site marginals. Squared Frobenius loss adds subadditively under the five commuting dephasings. Just as in the [Cartan gap proof](three_copy_fourier_cartan_gap.md#direct-rounding-of-the-six-site-supports), it gives
$$
v=\sum_x(1-\operatorname{Tr}(Q_x^2))\le \frac{810\eta}{1-\eta}.
$$

Let $R_x=|u_x\rangle\langle u_x|$ be a top rank-one eigenprojection of $Q_x$. Then $\|Q_x-R_x\|\le1-\lambda_{\max}(Q_x)\le1-\operatorname{Tr}(Q_x^2)$. On every axis line the sum of the three $R_x$ is within $v$ of identity in operator norm. The Gram matrix of its three unit columns has the same spectrum as this sum, and is within $v$ of identity as well. So pair overlaps on lines are at most $v$, and polar orthonormalization of a line costs at most $v$ per vector. Here and below norms without subscripts are operator norms, except on vectors.

Consider two parallel lines differing in one other coordinate. They are rows of a three-by-three slice, each of whose rows and columns has the same Gram bound. Put the first row within $v$ of an orthonormal basis $e_0,e_1,e_2$ by polar orthonormalization. Let $u_0,u_1,u_2$ be the second row, indexed by column. The column bound gives $|\langle e_j,u_j\rangle|\le2v$. After exchanging columns 1 and 2 if necessary, write $p=|\langle e_1,u_0\rangle|\ge q=|\langle e_2,u_0\rangle|$. Then $p\ge1/2$. The row overlap between $u_0,u_2$ gives $p|\langle e_1,u_2\rangle|\le v+2v+2v$, so $|\langle e_1,u_2\rangle|\le10v$ and $|\langle e_0,u_2\rangle|\ge1/2$. Next the overlap between $u_1,u_2$ gives $|\langle e_0,u_1\rangle|\le6v+40v^2\le7v$ and hence $|\langle e_2,u_1\rangle|\ge1/2$. Finally the overlap between $u_0,u_1$ gives $q\le10v$. The three second-row rays therefore match the distinct rays $e_1,e_2,e_0$, respectively, within projector operator norm $11v$. The paired first-row rays add at most $v$, giving a matching between the two lines within $12v$.

Fix one reference line along any axis in the five-dimensional string array. Any parallel line is reached by changing at most four coordinates of the reference line label. Composing the matchings and orthonormalizing the reference line gives every $R_x$ within $49v$ of a ray in one fixed orthonormal basis of the sixth qutrit. On any axis line, equal assigned labels for two rays would imply their projector distance is at most $98v$. Their overlap being at most $v$ gives a distance at least $\sqrt{1-v^2}>98v$. Thus the assignment uses every basis ray once on each line. It is the graph of an affine ternary parity equation by the [exact ternary permutation argument](fourier_endpoint_density.md#fully-commuting-cuts-and-parity-stabilizers).

Let $U_B$ be the product of order-three local phases for this parity equation, with its constant phase. The probability outside the assigned support is at most $v/243+(49v)^2$: each top eigenvalue has total deficit at most $v$, and the squared overlap loss against the selected ray is at most $(49v)^2$ per block. This gives
$$
\|(U_B-I)\psi\|^2
\le \frac{v}{81}+7203v^2
\le \frac65\frac v{81}
\le \frac{12\eta}{1-\eta}.
$$
The small numerical inequalities above are verified in rational arithmetic for the stated $\eta$.

## Counting cuts with five small deficits

Take all cuts having at least five incident deficits at most $\eta$. Their product phases have vector error at most $\epsilon=\sqrt{12\eta/(1-\eta)}$. The [projective commutator and Pauli rounding argument](three_copy_fourier_cartan_gap.md#local-projective-commutation-and-pauli-rounding) applies to this collection. A pair of product phases has combined error at most $2\epsilon$, so its local projective commutation error is at most $6\epsilon<1/290$. Local rounding costs at most 19 times this bound per factor. Therefore every rounded six-site Pauli $S_B$ has vector error at most $\xi=685\epsilon$, with
$$
\xi^2=\frac1{825}.
$$

The rounded Paulis commute, since their commutators are cube roots and have vector error at most $4\xi<\sqrt3$. Nine independent labels would have a common $+1$ projection of mass at least $1-9\xi^2/3=274/275$ by the commuting-projector union bound. This contradicts the strict [rank-nine bound](rank-nine-overlap.md#sharper-sector-bound) in the common local Pauli bases. Hence the label span has rank at most eight. For an independent generating set, its common projector $\Pi$ has mass at least $1-11\xi^2/3>1/3$. The other rounded Paulis agree in phase with the corresponding group elements, since a different phase would give vector error squared at least $3\langle\Pi\rangle>\xi^2$.

No nonidentity group label has weight at most five, because its $+1$ projection would have mass $1/3$. On $k\ge6$ sites the shortened rank is at most $2k-11$, since its fixed projector has mass greater than $1/3$ and the marginal has largest eigenvalue $3^{-(11-k)}$. These are exactly the hypotheses of the [shortening recurrence](fourier_endpoint_density.md#counting-by-shortening). It permits at most 159 distinct supports of weight six, so at most 159 cuts can have five small deficits.

Each remaining cut has at least two incident deficits greater than $\eta$. There are at least $462-159=303$ such cuts, and each unordered edge is counted twice. This proves the density bound. The exact commutator square is $2\delta/27$, giving the claimed threshold on each of the 303 pairs. Unrestricted AME(11,3) existence remains open.

[Registered comparison](../experiments/r04n-fourier-robust-density.manifest.json) · [Exact arithmetic output](../experiments/r04n-fourier-robust-density.output.json)

    python -B -S experiments/fourier_robust_density.py \
      experiments/r04n-fourier-robust-density.output.json
