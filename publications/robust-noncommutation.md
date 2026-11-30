# A Quantitative Density Bound for Noncommuting AME Parent Projectors

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Technical report **NC-06**, version **1.0** · **30 November 2026**

[PDF document](robust-noncommutation.pdf) · [LaTeX source](robust-noncommutation.tex)

## Abstract

For a hypothetical pure AME(11,3), consider the graph of its 462 six-site marginal-support projections, with edges joining supports that intersect in one qutrit. We obtain at least 303 of the 1,386 edges with squared normalized Hilbert--Schmidt commutator greater than $2/125423842527$. The argument combines quantitative local dephasing and Pauli rounding, a strict rank-nine fidelity restriction, and a finite shortening recurrence. The rank-nine restriction uses the length-eleven self-dual additive-code classification as an explicit external premise. Companion Lean code verifies recurrence domination, the complete eleven-site rank table, an incidence double count, and the exact rounding constants. The quantum rounding construction and its connection to the recurrence hypotheses remain analytical. The result is a quantitative necessary condition, not a resolution of unrestricted AME existence.

**Keywords:** parent projectors; noncommutation; Weyl operators; shortening; exact arithmetic; Lean.

## Setting and scope

For a normalized pure AME(11,3), write $P_B=243\rho_B$ for each six-site marginal support projection and extend it by the identity on the other five sites. Flat Schmidt spectra make these operators projections. Two six-subsets meet at one site exactly when, for some $i\in B$, the second is $B^c\cup\{i\}$. Every vertex therefore has six neighbors, and the graph has $462\cdot6/2=1386$ unordered edges.

All Hilbert--Schmidt norms below use normalized trace: $\|X\|_\tau^2=3^{-11}\operatorname{Tr}(X^\dagger X)$. The shared-qutrit Gram identity gives $\|[P_B,P_C]\|_\tau^2=2\delta/27$. The result establishes both how many pairs must fail to commute and an explicit threshold for each counted pair. The classification input is the absence of length-eleven trace-Hermitian self-dual additive GF(9) codes of distance six, from Danielsen [5].

## Main result and proof

**Theorem 1 (main statement).** For any hypothetical pure AME(11,3) state, at least **303 of the 1,386 unordered pairs** of six-site projectors sharing one qutrit have squared normalized Hilbert–Schmidt commutator above
$$
\frac{2}{125423842527}.
$$
The corresponding labeled Gram deficits satisfy $\delta>\eta$, where $\eta=1/4645327501$. The result combines [Cartan dephasing and local Pauli rounding](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/three_copy_fourier_cartan_gap.md), the [rank-nine fidelity bound](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/rank-nine-overlap.md#sharper-sector-bound), and the [shortening count](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/fourier_endpoint_density.md).

### Approximate parity from five small deficits

Use the [one-overlap Gram deficit](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/parent-commutator-energy.md#application-to-eleven-qutrits). Suppose that a six-site projector $P_B=243\rho_B$ has at least five incident deficits at most $\eta$. Choose those five sites, and dephase in the five local bases supplied by the Cartan argument. The resulting operator is block diagonal, with a positive contraction $Q_x$ on the sixth site for each of the 243 strings $x$ on the five dephased sites. Each $Q_x$ has trace one, and for each axis line in the strings the three blocks sum to identity, by the five-site marginals. Squared Frobenius loss adds subadditively under the five commuting dephasings. Just as in the [Cartan gap proof](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/three_copy_fourier_cartan_gap.md#direct-rounding-of-the-six-site-supports), it gives
$$
v=\sum_x(1-\operatorname{Tr}(Q_x^2))\le \frac{810\eta}{1-\eta}.
$$

Let $R_x=|u_x\rangle\langle u_x|$ be a top rank-one eigenprojection of $Q_x$. Then $\|Q_x-R_x\|\le1-\lambda_{\max}(Q_x)\le1-\operatorname{Tr}(Q_x^2)$. On every axis line the sum of the three $R_x$ is within $v$ of identity in operator norm. The Gram matrix of its three unit columns has the same spectrum as this sum, and is within $v$ of identity as well. So pair overlaps on lines are at most $v$, and polar orthonormalization of a line costs at most $v$ per vector. Here and below norms without subscripts are operator norms, except on vectors.

Consider two parallel lines differing in one other coordinate. They are rows of a three-by-three slice, each of whose rows and columns has the same Gram bound. Put the first row within $v$ of an orthonormal basis $e_0,e_1,e_2$ by polar orthonormalization. Let $u_0,u_1,u_2$ be the second row, indexed by column. The column bound gives $|\langle e_j,u_j\rangle|\le2v$. After exchanging columns 1 and 2 if necessary, write $p=|\langle e_1,u_0\rangle|\ge q=|\langle e_2,u_0\rangle|$. Then $p\ge1/2$. The row overlap between $u_0,u_2$ gives $p|\langle e_1,u_2\rangle|\le v+2v+2v$, so $|\langle e_1,u_2\rangle|\le10v$ and $|\langle e_0,u_2\rangle|\ge1/2$. Next the overlap between $u_1,u_2$ gives $|\langle e_0,u_1\rangle|\le6v+40v^2\le7v$ and hence $|\langle e_2,u_1\rangle|\ge1/2$. Finally the overlap between $u_0,u_1$ gives $q\le10v$. The three second-row rays therefore match the distinct rays $e_1,e_2,e_0$, respectively, within projector operator norm $11v$. The paired first-row rays add at most $v$, giving a matching between the two lines within $12v$.

Fix one reference line along any axis in the five-dimensional string array. Any parallel line is reached by changing at most four coordinates of the reference line label. Composing the matchings and orthonormalizing the reference line gives every $R_x$ within $49v$ of a ray in one fixed orthonormal basis of the sixth qutrit. On any axis line, equal assigned labels for two rays would imply their projector distance is at most $98v$. Their overlap being at most $v$ gives a distance at least $\sqrt{1-v^2}>98v$. Thus the assignment uses every basis ray once on each line. It is the graph of an affine ternary parity equation by the [exact ternary permutation argument](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/fourier_endpoint_density.md#fully-commuting-cuts-and-parity-stabilizers).

Let $U_B$ be the product of order-three local phases for this parity equation, with its constant phase. The probability outside the assigned support is at most $v/243+(49v)^2$: each top eigenvalue has total deficit at most $v$, and the squared overlap loss against the selected ray is at most $(49v)^2$ per block. This gives
$$
\|(U_B-I)\psi\|^2
\le \frac{v}{81}+7203v^2
\le \frac65\frac v{81}
\le \frac{12\eta}{1-\eta}.
$$
The small numerical inequalities above are verified in rational arithmetic for the stated $\eta$.

### Counting cuts with five small deficits

Take all cuts having at least five incident deficits at most $\eta$. Their product phases have vector error at most $\epsilon=\sqrt{12\eta/(1-\eta)}$. The [projective commutator and Pauli rounding argument](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/three_copy_fourier_cartan_gap.md#local-projective-commutation-and-pauli-rounding) applies to this collection. A pair of product phases has combined error at most $2\epsilon$, so its local projective commutation error is at most $6\epsilon<1/290$. Local rounding costs at most 19 times this bound per factor. Therefore every rounded six-site Pauli $S_B$ has vector error at most $\xi=685\epsilon$, with
$$
\xi^2=\frac1{825}.
$$

The rounded Paulis commute, since their commutators are cube roots and have vector error at most $4\xi<\sqrt3$. Nine independent labels would have a common $+1$ projection of mass at least $1-9\xi^2/3=274/275$ by the commuting-projector union bound. This contradicts the strict [rank-nine bound](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/rank-nine-overlap.md#sharper-sector-bound) in the common local Pauli bases. Hence the label span has rank at most eight. For an independent generating set, its common projector $\Pi$ has mass at least $1-11\xi^2/3>1/3$. The other rounded Paulis agree in phase with the corresponding group elements, since a different phase would give vector error squared at least $3\langle\Pi\rangle>\xi^2$.

No nonidentity group label has weight at most five, because its $+1$ projection would have mass $1/3$. On $k\ge6$ sites the shortened rank is at most $2k-11$, since its fixed projector has mass greater than $1/3$ and the marginal has largest eigenvalue $3^{-(11-k)}$. These are exactly the hypotheses of the [shortening recurrence](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/fourier_endpoint_density.md#counting-by-shortening). It permits at most 159 distinct supports of weight six, so at most 159 cuts can have five small deficits.

Each remaining cut has at least two incident deficits greater than $\eta$. There are at least $462-159=303$ such cuts, and each unordered edge is counted twice. This proves the density bound. The exact commutator square is $2\delta/27$, giving the claimed threshold on each of the 303 pairs. Unrestricted AME(11,3) existence remains open.

[Registered comparison](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/experiments/r04n-fourier-robust-density.manifest.json) · [Exact arithmetic output](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/experiments/r04n-fourier-robust-density.output.json)

    python -B -S experiments/fourier_robust_density.py \
      experiments/r04n-fourier-robust-density.output.json

## The finite shortening theorem

The recurrence used above is part of the formal companion, rather than an unchecked numerical table. For a shortened label space on $n$ sites and rank $r$, set $c_n=\min(8,\max(0,2n-11))$. Bound the number $T(n,r)$ of weight-six supports by $\binom n6$ and $(3^r-1)/2$. A one-dimensional full-support code with $n>6$ has no weight-six support. An inactive coordinate gives $T(n-1,r)$ when the shortened rank cap permits it.

If $m$ active coordinates have one-dimensional image and the others have two-dimensional image, counting single-coordinate shortenings gives

$$T(n,r)\le\max_m\left\lfloor\frac{mT(n-1,r-1)+(n-m)T(n-1,r-2)}{n-6}\right\rfloor.$$

Admissible $m$ satisfy the rank caps after deleting any number of rank-one coordinates. When $n-r=5$ and $r\ge3$, the ternary independence argument in [3] gives the additional restriction $m\le r+1$. Lean proves the recurrence is monotone and proves by induction that any count array satisfying these structural inequalities is bounded by its computed values. Kernel evaluation gives, at eleven sites and ranks zero through eight,

$$0,\ 1,\ 4,\ 12,\ 30,\ 66,\ 87,\ 114,\ 159.$$

The separate Lean incidence theorem applies to any relation between 462 vertices and 1,386 edges with exactly two ends per edge. If at most 159 vertices have selected degree below two, summing degrees proves that at least 303 edges are selected. The physical graph and the small-deficit-to-shortened-code construction supply these inputs analytically.

## Formal verification and its boundary

The module checks `shorteningStep_mono`, `shortening_recurrence_sound`, `eleven_shortening_table`, `eleven_support_bound`, `selected_edge_density`, and `exact_rounding_constants`. The finite table uses kernel reduction; the rational inequalities are exact. Neither the table value 159 nor the final incidence count 303 is taken as an unproved arithmetic assertion.

The recurrence theorem assumes the structural shortening inequalities. The density theorem assumes that at most 159 vertices have selected degree below two. Establishing these hypotheses for AME marginal projectors requires the analytical dephasing, parity labeling, local projective-commutation, Pauli-rounding, and shortened-code arguments. The shared-qutrit operator identity is also analytical in this release. The separately formalized rank-nine theorem retains the explicit `DanielsenDistanceBound` premise. The new module therefore verifies the **finite combinatorial and exact arithmetic core**, not the complete physical theorem from `IsAME` alone.

**Lean source:** [FourierRobustDensity.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/FourierRobustDensity.lean).

The release uses Lean 4.33.1 and Mathlib commit [`0df444a3`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). The verification record reports the actual build, source-scan and declaration-audit outcomes. Standard Lean axioms are distinguished from the explicit mathematical hypotheses of each theorem. A clean axiom audit does not discharge those hypotheses. [Verification record](https://github.com/wareshubham/AME-11-3/blob/main/publications/verification-2026-11-30.txt) · [Coverage manifest](https://github.com/wareshubham/AME-11-3/blob/main/publications/formalization-coverage-2026-11-30.json).

## Reproducibility

From the repository root, run the pinned Lean package:

```sh
cd lean
lake exe cache get
bash check.sh
```

The analytical source is pinned at commit [4cf5f42f](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/fourier_robust_density.md). The new formal files and publication artifacts are identified by their release commit and SHA-256 checksums in the publication record.

## Limitations and attribution

This repository technical report records a mathematical result and its current verification coverage. It has not undergone journal peer review, and no claim of academic priority is established by repository publication. Unrestricted AME(11,3) existence remains open. Shubham Ware is the human project author. ChatGPT 6.2 is credited as an AI contributor to mathematical development, formalization and writing; no institutional affiliation is asserted. Existing formal sources and their original licenses and author attributions remain intact.

## References

1. Quantitative proof and constants. [Source](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/fourier_robust_density.md).

2. Shared-qutrit Gram and commutator identity. [Source](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/parent-commutator-energy.md).

3. Endpoint density and shortening recurrence. [Source](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/fourier_endpoint_density.md).

4. Cartan dephasing, projective commutation and local Pauli rounding. [Source](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/three_copy_fourier_cartan_gap.md).

5. L. E. Danielsen, On the classification of Hermitian self-dual additive codes over GF(9), IEEE Transactions on Information Theory 58(8), 5500--5511 (2012), Section VI; arXiv:1106.2428 (2011). [Source](https://arxiv.org/abs/1106.2428).

6. Strict rank-nine sector bound and its classification premise. [Source](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/rank-nine-overlap.md).

