# A Quantitative Density Bound for Noncommuting AME Parent Projectors

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Technical report **NC-06**, version **1.1** · **30 November 2026**

[PDF document](robust-noncommutation.pdf) · [LaTeX source](robust-noncommutation.tex)

## Abstract

For a hypothetical pure AME(11,3), consider the graph of its 462 six-site marginal-support projections, with edges joining supports that intersect in one qutrit. We prove that at least 303 of the 1,386 edges have squared normalized Hilbert--Schmidt commutator greater than $2/125423842527$. The argument combines quantitative local dephasing and Weyl rounding, a strict rank-nine fidelity restriction, and a finite shortening recurrence. The companion Lean development proves the complete physical theorem: it constructs the marginal projectors and their Gram operators, derives the approximate product parities, rounds them in common local bases, obtains the actual shortened-code rank bounds, and counts the physical edges. The length-eleven self-dual additive-code classification remains an explicit external mathematical premise through `DanielsenDistanceBound`. The result gives a quantitative necessary condition for AME existence; unrestricted existence remains open.

**Keywords:** parent projectors; noncommutation; Weyl operators; shortening; exact arithmetic; Lean.

## Setting and scope

For a normalized pure AME(11,3), write $P_B=243\rho_B$ for each six-site marginal support projection and extend it by the identity on the other five sites. Flat Schmidt spectra make these operators projections. Two six-subsets meet at one site exactly when, for some $i\in B$, the second is $B^c\cup\{i\}$. Every vertex therefore has six neighbors, and the graph has $462\cdot6/2=1386$ unordered edges.

All Hilbert--Schmidt norms below use normalized trace: $\|X\|_\tau^2=3^{-11}\operatorname{Tr}(X^\dagger X)$. The shared-qutrit Gram identity gives $\|[P_B,P_C]\|_\tau^2=2\delta/27$. The result establishes both how many pairs must fail to commute and an explicit threshold for each counted pair. The classification input is the absence of length-eleven trace-Hermitian self-dual additive GF(9) codes of distance six, from Danielsen [5].

## Main result and proof

**Theorem 1 (main statement).** Assuming Danielsen's length-eleven distance classification, for any hypothetical pure AME(11,3) state, at least **303 of the 1,386 unordered pairs** of six-site projectors sharing one qutrit have squared normalized Hilbert–Schmidt commutator above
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

The rounded Paulis commute, since their commutators are cube roots and have vector error at most $4\xi<\sqrt3$. Choose independent generators directly from the original rounded family. Nine independent labels would have a common $+1$ projection of mass at least $1-9\xi^2/3=274/275$ by the commuting-projector union bound. This contradicts the strict [rank-nine bound](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/rank-nine-overlap.md#sharper-sector-bound) in the common local Weyl bases. Hence the label span $L$ has rank at most eight.

A basis selected from this original family constructs a common Weyl sector with projector $\Pi$ and mass
$$
p=\|\Pi\psi\|^2\ge1-11\xi^2/3\ge7/8.
$$
For every $u\in L$, the Weyl operator acts as a unit scalar on the sector and preserves its orthogonal complement. Splitting the expectation over these two subspaces therefore gives
$$
|\langle\psi,W_u\psi\rangle|\ge 2p-1\ge3/4.
$$
This bound applies to every label in the span, including labels obtained by linear combination of the selected generators.

For a site set $S$ of cardinality $k$, let $L_S$ be the labels in $L$ supported inside $S$, and let $r_S=\dim_{\mathbb F_3}L_S$. Actual subsystem Weyl Parseval and the AME marginal spectra give
$$
3^{r_S}\left(\frac34\right)^2
\le\sum_{\operatorname{supp}(u)\subseteq S}
 |\langle\psi,W_u\psi\rangle|^2
=3^k\operatorname{Tr}(\rho_S^2)
=3^{\max(0,2k-11)}.
$$
Because $3(3/4)^2>1$, this forces $r_S\le\max(0,2k-11)$. Together with $\dim L\le8$, it proves all the shortening caps required by the [shortening recurrence](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/proofs/fourier_endpoint_density.md#counting-by-shortening). That recurrence permits at most 159 distinct supports of weight six. Every rounded label retains exactly its original six-site support, so at most 159 cuts can have five small deficits.

Each remaining cut has at least two incident deficits greater than $\eta$. There are at least $462-159=303$ such cuts, and each unordered edge is counted twice. This proves the density bound. The exact commutator square is $2\delta/27$, giving the claimed threshold on each of the 303 pairs. Unrestricted AME(11,3) existence remains open.

[Registered comparison](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/experiments/r04n-fourier-robust-density.manifest.json) · [Exact arithmetic output](https://github.com/wareshubham/AME-11-3/blob/4cf5f42f7efc61205dcf4cfd0b85697b72139810/experiments/r04n-fourier-robust-density.output.json)

    python -B -S experiments/fourier_robust_density.py \
      experiments/r04n-fourier-robust-density.output.json

## The finite shortening theorem

The recurrence used above is part of the formal companion, rather than an unchecked numerical table. For a shortened label space on $n$ sites and rank $r$, set $c_n=\min(8,\max(0,2n-11))$. Bound the number $T(n,r)$ of weight-six supports by $\binom n6$ and $(3^r-1)/2$. A one-dimensional full-support code with $n>6$ has no weight-six support. An inactive coordinate gives $T(n-1,r)$ when the shortened rank cap permits it.

If $m$ active coordinates have one-dimensional image and the others have two-dimensional image, counting single-coordinate shortenings gives

$$T(n,r)\le\max_m\left\lfloor\frac{mT(n-1,r-1)+(n-m)T(n-1,r-2)}{n-6}\right\rfloor.$$

Admissible $m$ satisfy the rank caps after deleting any number of rank-one coordinates. When $n-r=5$ and $r\ge3$, the additional restriction is $m\le r+1$. The formal proof derives it from ternary radius-one Hamming sphere packing: $r+2$ such coordinates would produce a length-$r+2$, dimension-$r$ ternary code of minimum distance at least three, forcing $3^r(1+2(r+2))\le3^{r+2}$ and hence $r\le2$. Lean derives the coordinate ranks, double counts the actual shortened supports, and proves that their counts obey the recurrence. Kernel evaluation gives, at eleven sites and ranks zero through eight,

$$0,\ 1,\ 4,\ 12,\ 30,\ 66,\ 87,\ 114,\ 159.$$

Lean constructs the physical graph from the actual six-element subsets of eleven sites, proves its 462 vertices, 1,386 unordered edges and degree six, and identifies each incident edge with its shared site. The complete physical construction above proves that at most 159 vertices have selected degree below two. Summing degrees on this graph then proves that at least 303 edges are selected.

## Full physical formalization and hypotheses

Version 1.1 supplies the complete physical Lean proof of Theorem 1. The following final declaration belongs to namespace `AME113Results.ParentNoncommutationComplete`:

```lean
theorem physical_parent_noncommutation_density
    (hD : DanielsenDistanceBound)
    {psi : StateVector 11 3} (hpsi : IsAME psi) :
    Nat.le 303 (largeEdges psi).card
```

Here `largeEdges psi` is defined using the actual six-site marginal-support projectors and the strict threshold $2/125423842527$ on their normalized squared commutator norm. The proof has two explicit mathematical inputs: the normalized physical AME predicate and `DanielsenDistanceBound`. The latter states the classification consequence excluding distance-six length-eleven self-dual ternary additive codes; its classification proof remains external.

The checked construction proceeds through the following stages:

1. **Physical overlaps and dephasing.** `ParentCommutatorGram` proves the shared-site Gram identity from the actual reduced states. `ParentCartanDephasing` derives the quantitative Cartan loss. `ParentProductParity` constructs a genuine six-site product parity from five small incident deficits, including the positive block identities, polar rounding, quantum Latin assignment and affine ternary parity.
2. **A common physical Weyl basis.** `ParentProjectiveCommutation` derives local projective commutation from AME overlap flatness. `QutritCommonWeylRounding` proves the simultaneous local bound $19\mu$. `PhysicalRoundedWeylFamily` applies the actual tensor perturbation inequality, preserves the six-site supports and the AME condition, and obtains global error $\xi$ with $\xi^2=1/825$.
3. **Constructed sectors and shortening ranks.** `ApproximateWeylIsotropy` proves exact commutation of the rounded labels. `WeylSectorMass` constructs their common sector from the vector errors. `RoundedWeylRankCaps` selects original independent generators, applies the strict rank-nine sector theorem, and derives every shortening rank cap through the physical Parseval argument above.
4. **Actual support and edge counts.** `PauliSupportRecurrence` proves the bound of 159 for actual shortened label spaces, including the ternary Hamming-packing restriction. `PhysicalLowDegreeParities` constructs the parity family from the physical low-degree vertices. `ParentNoncommutationComplete` combines their support bound with the physical graph's degree count to prove the 303-edge conclusion.

The targeted strict build passed. The final theorem, its low-cut count, and the principal physical construction and rank-cap interfaces passed declaration audits with only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The proof uses kernel-checked finite arithmetic and exact rational constants. The complete declaration has no `sorry`, admitted proof, new axiom, or native-decision dependency.

**Lean entry point:** [ParentNoncommutationComplete.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/ParentNoncommutationComplete.lean). **Physical rounding:** [PhysicalRoundedWeylFamily.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/PhysicalRoundedWeylFamily.lean). **Physical rank caps:** [RoundedWeylRankCaps.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/RoundedWeylRankCaps.lean). **Finite recurrence:** [PauliSupportRecurrence.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/PauliSupportRecurrence.lean).

The release uses Lean 4.33.1 and Mathlib commit [`0df444a3`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). The verification records identify the checked declarations and source snapshots. Standard Lean axioms are distinguished from the explicit external classification hypothesis. [Physical verification record](https://github.com/wareshubham/AME-11-3/blob/main/publications/verification-physical-2026-11-30.txt) · [Physical declaration audit](https://github.com/wareshubham/AME-11-3/blob/main/publications/physical-axiom-audit-2026-11-30.json) · [Coverage manifest](https://github.com/wareshubham/AME-11-3/blob/main/publications/formalization-coverage-2026-11-30.json).

## Reproducibility

From the repository root, run the pinned Lean package:

```sh
cd lean
lake exe cache get
lake --wfail build AME113Results.ParentNoncommutationComplete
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

