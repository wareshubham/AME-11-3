# Formal Structural Constraints for AME(11,3)

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Technical report **FR-03**, version **1.0** · **29 November 2026**

**Source snapshot:** [ba5c319203a77aa8b0c17f4978da9ec5b09563ab](https://github.com/wareshubham/AME-11-3/tree/ba5c319203a77aa8b0c17f4978da9ec5b09563ab)

[PDF document](formal-results-update.pdf) · [LaTeX source](formal-results-update.tex)

## Abstract

We document a Lean formalization of structural restrictions on a hypothetical absolutely maximally entangled state of eleven qutrits. The package connects the AME marginal conditions to a product-basis support dichotomy, necessary conditions at its 761-term boundary, an unrestricted complex border-rank bound, quantitative restrictions on Pauli sectors and stabilizer spans, a conditional Schmidt-space obstruction, and specified phase-family exclusions. It also verifies finite certificates and feasible relaxations. Two classification results enter through explicit hypotheses, and prior amplitude and Golay theorems are imported with attribution. This report records the scope and reproducibility of the release; it does not establish priority, peer review, or a solution of the unrestricted AME(11,3) problem.

**Keywords:** absolute maximal entanglement; qutrits; Lean; support bounds; stabilizer states; tensor border rank.

## 1. Setting and verification boundary

A normalized state $\psi\in(\mathbb C^3)^{\otimes11}$ is AME when every five-site reduced density matrix is $I_{243}/243$. The formalization uses the state and marginal definitions of Open Quantum Problem 35. All conclusions below assume this AME condition; none asserts that such a state exists.

**Independent verification.** On 29 November 2026, the unchanged Lean 4.33.1 package passed `bash check.sh`: full build, 74-file source scan, and all 134 declaration audits, using only `propext`, `Classical.choice`, and `Quot.sound`. [Verification record](verification-2026-11-29.txt). This is a local reproduction; the separate Lean 4.19 fractional-support package has its own [CI evidence](https://github.com/wareshubham/AME-11-3/actions/runs/46261256665).

Two external premises must remain visible:

- `DanielsenDistanceBound`: every eleven-dimensional isotropic ternary Pauli-label space on eleven sites contains a nonzero label of weight at most five. The relevant theorems prove consequences of this classification statement; the classification itself is not proved in this package.
- `DelsarteGoethalsUniqueness`: every unrestricted 729-word ternary length-eleven code of minimum distance at least five is equivalent to the ternary Golay code under the stated Hamming relabeling. This premise is used only where explicitly indicated.

Both are ordinary theorem arguments, rather than added Lean axioms. Their mathematical validity is a separate dependency from the kernel's verification of each implication. [Definitions and scope](../proofs/lean-results.md)

## 2. Support gap and the 761-term boundary

**Theorem 1 (direct AME support dichotomy).** In every orthonormal product basis, the number $N$ of nonzero coefficients of an AME(11,3) satisfies

$$
N=729\qquad\text{or}\qquad N\ge761.
$$

`ame_11_3_support_gap` and `ame_11_3_product_basis_support_gap` derive this directly from the AME condition. They do not require either classification premise. This advances the formal connection beyond the separately verified, general scaled-weight theorem in [FS-01](fractional-support-gap.md).

The proof uses the formal atom bound $|\psi_x|^2\le1/729$. On positive coefficients define the deficit $d_x=1-729|\psi_x|^2$, and set it to zero elsewhere. Its total is $N-729$, and its small-coordinate marginals are integral. A minimal nonintegral marginal has at least two occupied points along each relevant coordinate line. Repeated projection forces at least 32 units of total deficit whenever any deficit is positive. [SupportGap](../lean/AME113Results/SupportGap.lean) · [ProductBases](../lean/AME113Results/ProductBases.lean)

**Theorem 2 (necessary equality structure).** If $N=761$, six selected sites each have two allowed symbols containing every coefficient with intermediate probability $0<|\psi_x|^2<1/729$. On this binary box, the **six-site deficit marginal** alternates between $t$ and $1-t$, with $0<t<1$, according to the parity of the chosen vertex. The corresponding five-site deficit marginals are zero or one.

These are `ame_11_3_support_eq_761_binary` and `ame_11_3_support_eq_761_parity`. They constrain intermediate probabilities and deficit marginals; they do not place the entire 761-point support in a six-dimensional binary cube. Attainability of 761 remains open.

**Corollary 2.1 (classification-dependent lower bound).** Under the Golay-uniqueness premise defined in Section 1, the 729 case is excluded and $N\ge761$ in every product basis. The proof combines the equality-case code structure with Ansh Mishra's imported arbitrary-phase Golay exclusion. [GolayCorollary](../lean/AME113Results/GolayCorollary.lean)

## 3. Quantitative Pauli-sector and stabilizer restrictions

Here a rank-$k$ Pauli sector means a common eigenspace of $k$ independent commuting Pauli labels; it does not mean a projector of matrix rank $k$.

**Theorem 3 (strict rank-nine mass gap).** Assume `DanielsenDistanceBound`. For every rank-nine sector with orthogonal projector $\Pi$,

$$
\|\Pi\psi\|^2<\frac{274}{275},\qquad
\|(I-\Pi)\psi\|^2>\frac1{275}.
$$

No Pauli symmetry of $\psi$ is assumed. The theorem strengthens the earlier $425/426$ sector bound and, in particular, excludes exact membership in any such sector. [RankNineJoint](../lean/AME113Results/RankNineJoint.lean)

For the proof, normalize the projection to a logical two-qutrit state and let $\varepsilon=(1-t)/t$, where $t=\|\Pi\psi\|^2$. The classification and low-weight AME identities force small expectations in every logical commuting subgroup. The incidence calculation forces at least eleven small directions. Combining dephasing with the sharp joint-table bound gives

$$
4\le\frac{29}{8}+\frac{203}{2}\varepsilon+
\frac{2009}{6}\varepsilon^2.
$$

At $\varepsilon=1/274$, the right side is $4-23/225228$, yielding the strict contradiction. The auxiliary probability-table theorem has sharp purity cap $5/24$; finite certificates cover all 18,564 choices of six active boundaries using 233 representatives and 108 affine symmetries. [Derivation](../proofs/rank-nine-overlap.md) · [LogicalLine](../lean/AME113Results/LogicalLine.lean)

Under the same classification premise, the package also proves:

| Object tested against an AME state | Probability bound | Formal source |
|:---|:---|:---|
| Any unit eleven-qutrit stabilizer state $G$ | $\lvert\langle G,\psi\rangle\rvert^2\le1/3$ | [WeylSpectrum](../lean/AME113Results/WeylSpectrum.lean) |
| Any rank-ten Pauli sector | Sector mass $\le2/3$ | [RankTen](../lean/AME113Results/RankTen.lean) |
| Span of any two unit stabilizer states | Projection mass $\le35/36$ | [TwoStabilizerSpan](../lean/AME113Results/TwoStabilizerSpan.lean) |

The two stabilizer states in the last row may belong to different stabilizer bases. The proofs combine low-weight vanishing, exact Weyl spectral identities, and stabilizer-overlap geometry.

## 4. Conditional Schmidt spaces and phase families

**Theorem 4 (eleven-qutrit conditional obstruction).** With Danielsen's classification premise, the ten-site Schmidt space opposite any single qutrit contains no unit stabilizer state. `SchmidtErasure` constructs its rank-three orthogonal projector and proves the four-site Pauli erasure identity. `ConditionalStabilizer` then combines a nonzero Weyl transition with the one-site symplectic extension argument. [SchmidtErasure](../lean/AME113Results/SchmidtErasure.lean) · [ConditionalStabilizer](../lean/AME113Results/ConditionalStabilizer.lean)

This formal theorem concerns eleven qutrits. The general odd-number-of-qutrits reduction in [CS-02](conditional-stabilizer.md) remains an analytical manuscript statement. Separate six-, seven-, and nine-ray support lemmas retain their basis-level hypotheses; their remaining physical applications are not asserted here as completed theorems.

**Theorem 5 (specified phase masks).** Under the Danielsen premise, neither of the following masks turns a normalized eleven-qutrit stabilizer reference into an AME state:

1. Arbitrary coordinate phases $\eta^{a(x)}$, where $\eta$ is a primitive $p^k$-th root, $p\ne3$ is prime, and $k\ge1$.
2. A root-of-unity mask satisfying $f(2o-x)=\overline{f(x)}$ on the support, for a supported origin $o$.

Both results also apply to the explicit normalized affine-support quadratic references in the package. Lean proves flat affine stabilizer support, the masked Weyl expectation formula, and the required cyclotomic nonvanishing. These statements preserve reference magnitudes and do not cover arbitrary amplitude deformations. [StabilizerSupport](../lean/AME113Results/StabilizerSupport.lean) · [AntipodalMasks](../lean/AME113Results/AntipodalMasks.lean)

## 5. Tensor geometry and finite-family exclusions

**Theorem 6 (complex border rank).** Every hypothetical AME(11,3) has complex tensor border rank at least **244**. Arbitrary complex product factors and coefficients are allowed, including limits of decompositions. The proof establishes persistence of flattening-range membership, excludes coalescing product rays through tangent constraints, and applies the product-overlap bound to rule out a 243-term limit. [BorderRankAME](../lean/AME113Results/BorderRankAME.lean) · [ProductLimits](../lean/AME113Results/ProductLimits.lean)

`no_three_diagonal_reductions` excludes the three specified six-site extensions of a common five-site base from being simultaneously diagonal in the compatible product-basis arrangement encoded by its cut permutations. Its proof reduces to a nine-row orthogonal-array dimension obstruction. [DiagonalReductions](../lean/AME113Results/DiagonalReductions.lean)

`RankEight.no_graph_sector_ame` excludes **eleven recorded rank-eight graph subcodes**, in every joint eigenspace and with arbitrary eigenvalues. Exact physical representative weights, syndrome right inverses, and dephasing certificates connect the finite logical contradiction to those physical sectors. This is not an exclusion of all rank-eight Pauli sectors. [RankEightGraph](../lean/AME113Results/RankEightGraph.lean)

## 6. Certificates, feasible relaxations, and remaining work

The release also includes exact Weyl Parseval and dephasing identities, two-copy swap probabilities, selected three-copy graph minors, and a rational witness satisfying the grouped-branch relaxation with all **891** complementary contractions. The rank-nine dephasing relaxation has a separate exact twelve-direction feasible witness. These feasibility results identify limitations of the relaxations; they supply no AME state. The graph-state derivation connecting the recorded three-copy minors to swap moments remains pending. [GroupedBranches](../lean/AME113Results/GroupedBranches.lean) · [RankNineRelaxation](../lean/AME113Results/RankNineRelaxation.lean) · [Full inventory](../proofs/lean-results.md)

The separately merged Python certificates address a two-logical-qutrit joint-cap exclusion and a feasible factorized three-copy PPT relaxation. Their verification records should be reported separately from the Lean audit; the latter is not a proof that every computational artifact is formalized.

## 7. Reproduction, attribution, and publication status

Three packages coexist: `formal/` and `formalization/` use Lean 4.19, while this release's `lean/` uses **Lean 4.33.1**, with Mathlib pinned to `0df444a360eaa60ab8c11dca51a86af692955474`. A successful build of one package does not verify another. From `lean/`, run:

```sh
lake exe cache get
bash check.sh
```

The checker builds with warnings treated as errors, scans proof sources, and audits **134 selected declarations: eight imported declarations and 126 `AME113Results` declarations**. This is an audit count, not a claim of 134 new theorems. Its allowed axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. [Build instructions](../lean/README.md) · [Audit inventory](../lean/AME113Results/Axioms.lean) · [Reproduced axiom report](axiom-audit-2026-11-29.json)

Ansh Mishra's prior `AME113` project supplies the max-atom bound, the earlier 729-or-at-least-735 support result, and the arbitrary-phase Golay exclusion. Its source is pinned to [ae6b472](https://github.com/anshM123/AME-11-3/tree/ae6b47252c971a08b00f907541316b7dc4959622/lean); license notices are retained. The imported problem definitions originate in Formal Conjectures. Danielsen's classification and Delsarte–Goethals uniqueness remain the explicit external premises described above. [Sources and priority limitations](../literature/lean-results-priority.md)

This public technical report credits Shubham Ware as human author and ChatGPT 6.2 as an AI contributor. It is not a peer-reviewed article. The unrestricted existence of AME(11,3), including attainability of the 761-term boundary, remains open.
