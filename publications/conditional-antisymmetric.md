# Antisymmetric Contractions and Conditional Purity Bounds for AME(11,3)

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Technical report **AS-05**, version **1.1** · **30 November 2026**

[PDF document](conditional-antisymmetric.pdf) · [LaTeX source](conditional-antisymmetric.tex)

## Abstract

We study the ten-qutrit conditional Schmidt spaces of a hypothetical absolutely maximally entangled state of eleven qutrits. Compressing the product of ten local antisymmetric projections gives a positive Gram operator whose partial trace is exactly $I_3/6912$. Every unit conditional vector therefore has average normalized five-site purity defect between $3/7$ and $4/7$, and the Haar mean is $1/2$. The bound concerns the average over the 252 five-site cuts of the conditional vector. The companion Lean development proves the physical interval and Haar mean directly from the AME marginal equations. It constructs the actual conditional amplitudes, partial traces and swap operators, and derives the required fourth moments from unitary invariance of a probability measure on the logical unit sphere. No stabilizer-classification premise is needed.

**Keywords:** absolute maximal entanglement; qutrits; antisymmetric projection; conditional purity; Lean.

## Setting and scope

A normalized vector $\psi\in(\mathbb C^3)^{\otimes11}$ is AME(11,3) when every five-site reduction is $I_{243}/243$. Fixing one physical site gives a three-dimensional Schmidt space on the other ten sites. The question addressed here is how entangled every vector in that space must remain after postselection.

The two-copy swap method expresses subsystem purities as expectations of local permutation operators. This is part of the general weight-enumerator and shadow-inequality framework [2]. Here we use a mixed-input swap contraction to compute a scalar partial trace on the conditional space. The report records a necessary condition for a hypothetical AME state; it does not assert that such a state exists.

## Main result and proof

**Theorem 1 (main statement).** For every hypothetical pure AME(11,3), every one-site postselection and every normalized conditional ten-qutrit vector $v$ from that postselection satisfy
$$
 \frac37\le
 \frac1{252}\sum_{|J|=5}\bigl(243\operatorname{Tr}[(\rho_J^v)^2]-1\bigr)
 \le\frac47.
$$
The Haar mean over the three-dimensional conditional Schmidt space is exactly $1/2$. This applies in every basis at the conditioned site. The result comes from an exact scalar partial trace of a compressed two-copy operator.

### Antisymmetric contraction

Fix the conditioned site and write the AME vector as $3^{-1/2}\sum_a|a\rangle V|a\rangle$, where $V:\mathbb C^3\to(\mathbb C^3)^{\otimes10}$ is an isometry. Put $\Pi=VV^\dagger$. Let $F_i$ swap the two copies at physical site $i$ and define
$$
 T=(V^\dagger\otimes V^\dagger)\prod_{i=1}^{10}\frac{I-F_i}{2}(V\otimes V).
$$
It is positive and supported on the symmetric logical two-copy subspace, because ten local antisymmetric signs multiply to one. Equivalently, using the local Levi-Civita contraction to identify $\wedge^2\mathbb C^3$ with the dual qutrit, $T$ is the Gram operator of the resulting bilinear contraction on the conditional space.

For a unit logical vector $x$, put $v=Vx$. Expanding the swaps gives
$$
 \langle x|\operatorname{Tr}_2 T|x\rangle
 =2^{-10}\sum_{S\subseteq[10]}(-1)^{|S|}
       \operatorname{Tr}(\rho^v_S\Pi_S),
 \qquad \Pi_S=\operatorname{Tr}_{S^c}\Pi .
$$
This uses the swap identity for the two inputs $|v\rangle\langle v|$ and $\Pi$. At $|S|\le5$, maximal mixing gives $\Pi_S=3^{1-|S|}I$. At $|S|\ge6$, set $t=10-|S|\le4$. In a basis on $S^c$ one may write
$$
 V|a\rangle=3^{-t/2}\sum_u |u\rangle |f_{a,u}\rangle .
$$
The $f_{a,u}$ are orthonormal over both labels, since the original marginal on the reference together with $S^c$ is maximally mixed. Consequently $\Pi_S$ is $3^{-t}$ times a projector containing the support of $\rho^v_S$, so the overlap equals $3^{-t}$. Thus the partial trace is scalar and evaluates to
$$
 \operatorname{Tr}_2 T
 =2^{-10}\left[
    \sum_{s=0}^5(-1)^s\binom{10}{s}3^{1-s}
    +\sum_{s=6}^{10}(-1)^s\binom{10}{s}3^{s-10}
  \right]I_3
 =\frac{I_3}{6912}.
$$
Positivity gives $0\le\langle x\otimes x,T(x\otimes x)\rangle\le1/6912$, by bounding this one term with the sum over an orthonormal basis containing $x$ on the second copy. Its Haar mean is $\operatorname{Tr}(T)/6=1/13824$, since the average of $|x\otimes x\rangle\langle x\otimes x|$ is the normalized projector onto the six-dimensional symmetric subspace.

### Conditional five-site purities

Apply the swap expansion instead with both copies equal to $v$. Each marginal on at most four sites is maximally mixed, from the corresponding marginal including the reference site. Purity matches complementary purities. Hence
$$
 1024\langle x\otimes x,T(x\otimes x)\rangle
 =2\sum_{s=0}^{4}(-1)^s\binom{10}{s}3^{-s}
   -\sum_{|J|=5}\operatorname{Tr}[(\rho_J^v)^2]
 =\frac{44}{27}-\sum_{|J|=5}\operatorname{Tr}[(\rho_J^v)^2].
$$
Substitution gives the claimed interval and mean. The partial-trace constraint fixes the marginal of the antisymmetric Gram operator. The remaining obstruction would require coupling that operator to contractions with other swap patterns or to the corresponding operators for other reference sites.

## Physical formalization in Lean

The formal state is `psi : StateVector 11 3`, with the ordinary `IsAME psi` hypothesis. The conditional amplitude is defined from the actual tensor coefficients by

$$v_x(z)=\sum_{a=0}^2x_a\psi(a,z).$$

Normalization of this conditional vector implies $\sum_a|x_a|^2=3$. All reduced matrices in the formal conclusion are finite partial traces of $v_x$. The quantity `conditionalAverageDefect psi x` is exactly the average in Theorem 1 over the 252 five-element subsets.

The proof derives conditional marginal identities, complementary purities, mixed swap contractions, and the scalar coefficient $1/6912$ from `IsAME`. The product of ten actual antisymmetric swap projections is proved to be an orthogonal projection. Its nonnegative quadratic form and the mixed row-trace identity yield

$$0\le q(v_x)\le\frac1{6912},\qquad
\overline d(v_x)=\frac47-\frac{6912}{7}q(v_x).$$

Consequently, the final interval theorem takes only the AME hypothesis and normalization of the conditional vector. It does not require a scalar Gram equation or a swap identity as an additional premise.

For the Haar assertion, `IsSphereHaar mu` means that the measure is supported almost surely on the unit sphere and is invariant under each actual unitary on $\mathbb C^3$; it is accompanied by `IsProbabilityMeasure mu`. The proof derives fourth coordinate moments from these invariances, proves integrability of the physical swap expressions, and computes every five-cut mean purity as $1/162$. Finite summation gives the defect mean $1/2$. No moment formula is assumed. The measure assumptions specify the invariant sphere probability being integrated against.

The principal declarations in namespace `AME113Results.AS` are:

- `conditional_purity_interval_of_ame_norm`: the physical interval for every normalized conditional vector.
- `conditional_purity_interval_at_every_site_and_basis`: the interval at any of the eleven sites after any product unitary.
- `conditional_five_purity_haar_mean`: physical mean purity $1/162$ for each five-site cut.
- `conditional_purity_haar_mean_of_ame`: physical mean defect $1/2$.
- `conditional_purity_haar_mean_at_every_site_and_basis`: the mean at every site and in every product basis.

**Verification status:** the physical interval and Haar mean are formalized from `IsAME` and checked by the Lean kernel. The final declaration audit contains only `propext`, `Classical.choice`, and `Quot.sound`, the standard axioms allowed by the repository. There is no stabilizer classification hypothesis. The earlier general Hilbert-space Gram theorem remains available as an independent result.

**Lean sources:** [ConditionalAntisymmetricPhysical.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/ConditionalAntisymmetricPhysical.lean) and [ConditionalAntisymmetricHaar.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/ConditionalAntisymmetricHaar.lean), together with their explicit physical partial-trace, projection and Haar-moment dependencies.

The package uses Lean 4.33.1 and Mathlib commit [`0df444a3`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). [Physical verification record](verification-physical-2026-11-30.txt) · [Coverage manifest](formalization-coverage-2026-11-30.json).

## Reproducibility

From the repository root, run the pinned Lean package:

```sh
cd lean
lake exe cache get
lake --wfail build AME113Results.ConditionalAntisymmetricHaar
bash check.sh
```

The analytical source is pinned at commit [ecc0691b](https://github.com/wareshubham/AME-11-3/blob/ecc0691b6ff7a00ee18ef227fb4c9d74fa40b130/proofs/conditional-antisymmetric-map.md). The new formal files and publication artifacts are identified by their release commit and SHA-256 checksums in the publication record.

## Limitations and attribution

This repository technical report records a mathematical result and its current verification coverage. It has not undergone journal peer review, and no claim of academic priority is established by repository publication. Unrestricted AME(11,3) existence remains open. Shubham Ware is the human project author. ChatGPT 6.2 is credited as an AI contributor to mathematical development, formalization and writing; no institutional affiliation is asserted. Existing formal sources and their original licenses and author attributions remain intact.

## References

1. Source proof and derivation. [Source](https://github.com/wareshubham/AME-11-3/blob/ecc0691b6ff7a00ee18ef227fb4c9d74fa40b130/proofs/conditional-antisymmetric-map.md).

2. F. Huber, C. Eltschka, J. Siewert and O. Gühne, Bounds on absolutely maximally entangled states from shadow inequalities, and the quantum MacWilliams identity, J. Phys. A 51, 175301 (2018). [Source](https://arxiv.org/abs/1708.06298).

