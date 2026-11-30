# A Strict Upper Bound on the Positive Gap of the AME(11,3) Parent Hamiltonian

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Technical report **PG-07**, version **1.0** · **30 November 2026**

[PDF document](parent-positive-gap.pdf) · [LaTeX source](parent-positive-gap.tex)

## Abstract

We derive the strict upper bound $\Delta<245/526$ for the smallest positive eigenvalue of the normalized six-site parent Hamiltonian of any hypothetical pure AME(11,3). The conclusion allows arbitrary ground-space dimension. Its quantitative core is an eleven-variable impurity optimization under first-five and total-miss constraints. A sharp affine lower bound yields $922/245$; equality would require an integer count to equal $68/23$, proving strictness. Companion Lean code verifies the miss-count inequality, the real-variable optimization including its equality obstruction, the passage to weighted sectors, and the final variational implication. The quantum sector decomposition, rank-six shadow bounds, and one-site Weyl trial identities are analytical dependencies. The inequality is an upper bound on the first positive eigenvalue and does not establish a nonexistence theorem.

**Keywords:** parent Hamiltonian; spectral gap; sector impurity; variational bound; exact optimization; Lean.

## Setting and scope

Let $\psi$ be a normalized AME(11,3) vector. For each six-site subset $D$, define $Q_D=243\rho_D^\psi\otimes I_{D^c}$ and

$$H=\frac1{462}\sum_{|D|=6}(I-Q_D),\qquad\mathcal G=\ker H.$$

Every summand is positive and annihilates $\psi$. We use $\Delta$ for the smallest strictly positive eigenvalue of $H$. The normalization by 462 is essential to the numerical value below. The result is an **upper** bound, valid even when $\dim\mathcal G>1$. It supplies no assertion that a hypothetical AME state or its Hamiltonian actually exists.

## Main result and proof

**Theorem 1 (main statement).** For every hypothetical pure AME(11,3), the smallest positive eigenvalue of the normalized six-site parent Hamiltonian satisfies $\Delta<245/526$. This sharpens the preceding [$245/516$ bounds](https://github.com/wareshubham/AME-11-3/blob/9c1af6dcecfdb765c78c0ba5b6423c1c0fb20c65/proofs/parent-sector-shadow-bounds.md).

For a normalized ground sector, write $U=\sum_{i=1}^{11}(1-\operatorname{Tr}\rho_i^2)$. The sector-shadow analysis proves that its five-site rank $r$ is at least six and, when $r=6$, that $U\ge110/23$. We show $U>922/245$ for $r\ge7$.

Let $q_i=1-\lambda_{\max}(\rho_i)$, and sort these miss probabilities in increasing order. Measure the corresponding largest-eigenvalue projections on all sites, and let $K$ be the number of misses. The sector marginal on each five-set is a rank-$r$ projection divided by $r$, so the all-hit probability on any such set is at most $1/7$. The union bound on the first five sites gives $\sum_{i=1}^5q_i\ge6/7$. The average all-hit probability over five-sets is $\mathbb E[\binom{11-K}{5}/462]\le1/7$. The integer inequality $\binom{11-K}{5}/462\ge(19-5K)/33$ for $0\le K\le11$ then gives $\sum_iq_i\ge20/7$.

For miss probability $q$, the impurity is at least $q$, since the purity is at most the largest eigenvalue. It is also at least $2q(1-q)$, by bounding the sum of squares of the other eigenvalues by $q^2$. Set $s=q_5$, so $s\ge6/35$.

If $s\le1/2$, then on $s\le q\le1/2$ the concave quadratic $2q(1-q)$ lies above its chord from $s$ to $1/2$. The chord has value $(1-2s)q+s$. For $q\ge1/2$ the same affine bound holds because $q\ge(1-2s)q+s$. Thus the last seven sites have this affine bound, and the first four have the bound $2(1-s)q_i$, which has slope one greater. Summing gives
$$
 U\ge (1-2s)\sum_iq_i+\sum_{i=1}^{4}q_i+7s
 \ge (1-2s)\frac{20}{7}+\frac67-s+7s
 =\frac{26}{7}+\frac{2s}{7}\ge\frac{922}{245}.
$$
Equality would require $s=6/35$, $\sum_i q_i=20/7$, and $q_1=\cdots=q_5=s$. At this $s$, the affine bound on the last seven sites is strict except at $q=s$ and $q=1/2$, by strict concavity on the interval and strict comparison with $q$ above it. It would follow that $k$ of the eleven sites have rate $1/2$ and all others have rate $6/35$. Their sum can be $20/7$ only if $k=68/23$, which is impossible.

If $s>1/2$, use the impurity bound $q_i$ on all sites. The first four rates sum to at least $6/7-s$, and the last seven contribute at least $7s$. Hence $U\ge6/7+6s>27/7>922/245$.

This proves $U>922/245$ at every sector rank, including rank six. For the normalized parent Hamiltonian, the [one-site Weyl trials](https://github.com/wareshubham/AME-11-3/blob/9c1af6dcecfdb765c78c0ba5b6423c1c0fb20c65/proofs/parent-ground-algebra.md#upper-bound-on-the-positive-gap) have summed energies 36 and summed squared norm perpendicular to the ground space $66+3\sum_j p_j U_j$, where the sector probabilities $p_j$ sum to one. The variational inequality gives $\Delta<36/(66+3(922/245))=245/526$. The bound allows any ground-space dimension.

## Analytical sector and variational inputs

The ground-space algebra in [2] identifies an orthonormal basis of sectors $\psi_j$, with positive integer five-site ranks $r_j$ and weights $p_j=r_j/243$. Each five-site marginal of sector $j$ is a rank-$r_j$ projection divided by $r_j$. Its proof uses unique local matrix representatives on every five-set, connectivity and an odd cycle in the graph of disjoint five-sets, and simultaneous diagonalization of the resulting commutative star algebra.

The sector-shadow argument in [3] shows $r_j\ge6$; for $r_j=6$ it gives $U_j\ge110/23>922/245$. For $r_j\ge7$, the miss-probability argument and strict optimization in the main proof apply. These inputs are needed for every sector, rather than just for the original vector.

Applying the eight nonidentity local Weyl operators at each of eleven sites gives 88 normalized trial vectors. The local Weyl twirl shows that their parent energies sum to 36. Sector orthogonality and single-qutrit Parseval show that the sum of their squared norms perpendicular to $\mathcal G$ is

$$66+3\sum_jp_jU_j.$$

The operator inequality $H\ge\Delta(I-\Pi_{\mathcal G})$ yields

$$\Delta\left(66+3\sum_jp_jU_j\right)\le36.$$

Because the sector weights are nonnegative and sum to one, strictness of every sector impurity survives averaging. This gives the strict upper bound without assuming a unique ground state. The paper's numerical threshold is formalized from this variational inequality; the construction proving that it holds for the physical Hamiltonian remains analytical.

## Formal verification and its boundary

The Lean companion includes `five_hit_affine_lower`, `expected_misses_lower`, `impurity_chord`, and `strict_impurity_bound`, together with weighted-sector and spectral consequences. The strict optimization is proved for four rates at most the separating fifth rate and seven rates at least that rate. It assumes the first-five sum bound, total-miss bound, and the two elementary lower bounds on each impurity. It then derives strictness, rather than assuming $U>922/245$.

The finite miss-count inequality is checked for every integer from zero to eleven. The equality analysis uses the integrality obstruction that $23k=68$ has no integer solution. The quantum correspondence between miss probabilities, density-matrix eigenvalues and impurities, the ground-sector decomposition, the rank-six case, and the trial-vector energy identities remain analytical. Thus the release provides a **Lean-verified strict optimization and variational core**, with its physical input hypotheses visible.

**Lean source:** [ParentPositiveGap.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/ParentPositiveGap.lean).

The release uses Lean 4.33.1 and Mathlib commit [`0df444a3`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). The verification record reports the actual build, source-scan and declaration-audit outcomes. Standard Lean axioms are distinguished from the explicit mathematical hypotheses of each theorem. A clean axiom audit does not discharge those hypotheses. [Verification record](https://github.com/wareshubham/AME-11-3/blob/main/publications/verification-2026-11-30.txt) · [Coverage manifest](https://github.com/wareshubham/AME-11-3/blob/main/publications/formalization-coverage-2026-11-30.json).

## Reproducibility

From the repository root, run the pinned Lean package:

```sh
cd lean
lake exe cache get
bash check.sh
```

The analytical source is pinned at commit [9c1af6dc](https://github.com/wareshubham/AME-11-3/blob/9c1af6dcecfdb765c78c0ba5b6423c1c0fb20c65/proofs/parent-positive-gap.md). The new formal files and publication artifacts are identified by their release commit and SHA-256 checksums in the publication record.

## Limitations and attribution

This repository technical report records a mathematical result and its current verification coverage. It has not undergone journal peer review, and no claim of academic priority is established by repository publication. Unrestricted AME(11,3) existence remains open. Shubham Ware is the human project author. ChatGPT 6.2 is credited as an AI contributor to mathematical development, formalization and writing; no institutional affiliation is asserted. Existing formal sources and their original licenses and author attributions remain intact.

## References

1. Strict positive-gap proof. [Source](https://github.com/wareshubham/AME-11-3/blob/9c1af6dcecfdb765c78c0ba5b6423c1c0fb20c65/proofs/parent-positive-gap.md).

2. Ground algebra, sectors and Weyl variational trials. [Source](https://github.com/wareshubham/AME-11-3/blob/9c1af6dcecfdb765c78c0ba5b6423c1c0fb20c65/proofs/parent-ground-algebra.md).

3. Sector rank and shadow bounds. [Source](https://github.com/wareshubham/AME-11-3/blob/9c1af6dcecfdb765c78c0ba5b6423c1c0fb20c65/proofs/parent-sector-shadow-bounds.md).

4. Parent-projector Weyl twirl. [Source](https://github.com/wareshubham/AME-11-3/blob/9c1af6dcecfdb765c78c0ba5b6423c1c0fb20c65/proofs/parent-projector-weyl-twirl.md).

