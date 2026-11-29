# Additional Structural Obstructions for AME(11,3)

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Technical report **BR-04**, version **1.0** · **29 November 2026**

[PDF document](research-branch-results.pdf) · [LaTeX source](research-branch-results.tex)

## Abstract

We record four principal unmerged research-branch developments concerning a hypothetical absolutely maximally entangled state of eleven qutrits: an analytical complex border-rank bound of 261; exclusion of support in at most four ternary Golay cosets; exclusion of 9,841 anchored graph-basis encoding spaces; and an expanded Lean source statement for five-wise uniform ternary probabilities. The first three results combine analytical arguments and, where indicated, finite certificates. They are not presented as complete Lean-verified theorems. The probability corollary has a repository-reported local Lean check. We also index additional two-site, phase-family, and logical-input obstructions with their distinct evidence grades. Each result is tied to an immutable source snapshot. The unrestricted AME(11,3) existence question remains open.

**Keywords:** absolute maximal entanglement; tensor border rank; ternary Golay code; Weyl expectations; finite certificates.

## 1. Status and conventions

An AME(11,3) is a normalized pure state whose every five-site marginal is $I_{243}/243$. All obstructions below are consequences of that condition. A research-branch snapshot is a public source record, not evidence of peer review, novelty, or integration into the verified main package.

**Verification status.** Independent reruns of the pinned finite verifiers passed on 29 November 2026. The four-coset screen reproduced all 2,332,880 normalized supports and 5,368 orbit representatives, and the residual-mass verifier closed all 24 remaining orbits. The anchored encoder verifier reproduced all 9,841 extensions, partitioned into 8,974 and 867 exclusions, with no survivors. The archived source files remained unchanged. These computational checks are separate from review of the analytical arguments. For the 261 border-rank proof, only its rational arithmetic was independently replayed. Sections 2–4 have no end-to-end Lean verification claimed here. Section 5 retains a source-reported local check, with no independently reproduced build or new successful CI run cited for that branch. [Verification record](verification-2026-11-29.txt)

## 2. Complex border rank at least 261

**Theorem 1 (analytical).** A hypothetical AME(11,3) cannot be a norm limit of sums of at most 260 eleven-site complex product tensors. Its complex border rank is therefore at least **261**. The product factors and coefficients are arbitrary; orthogonality and bounded coefficients are not assumed.

The following is the complete argument from the [pinned border-rank proof](https://github.com/wareshubham/AME-11-3/blob/6b73df9f0d627a64b1eb7cebf3f09e341532adc0/proofs/product-border-rank-261.md).

**Proof.** A five-versus-six flattening first gives $r\ge243$. Suppose $243\le r\le260$ product terms suffice in the limit. Fix seven sites $T$. For each approximant, let $W_{S,n}$ span its restricted product factors for $S=T$ and the seven sets $S=T\setminus\{i\}$.

Pad shorter decompositions to $r$ terms and perturb the factors so every one of these finitely many spans has dimension $r$. Each full-rank condition is nonempty and algebraically open because $r<3^{|S|}$; their finite intersection is dense. Perturbations can be chosen separately for each approximant to preserve the tensor limit, even when coefficients diverge. Compactness of the Grassmannians gives simultaneous limits $W_S$. Passing projector identities to the limit shows that $W_S$ contains the corresponding marginal support and that

$$
W_T\subseteq W_{T\setminus\{i\}}\otimes\mathbb C_i^3.
$$

Let $Q$ be the seven-site marginal-support projector, of rank 81. Lift each six-site support projector by the identity on its missing site, obtaining projectors $P_i$ of rank 729. Their ranges contain that of $Q$. For distinct $i,j$, tracing each six-site support projector onto the five common sites gives the identity: that projector equals 243 times its marginal. Consequently $\operatorname{Tr}(P_iP_j)=243$.

On $Q^\perp$, whose dimension is $D=2187-81=2106$, set $R_i=P_i-Q$. Then

$$
\operatorname{rank}R_i=648,\qquad
\operatorname{Tr}(R_iR_j)=162\quad(i\ne j).
$$

Let $X$ project onto $W_T\cap Q^\perp$, of rank $x=r-81$. The lifted limiting six-site span has rank $3r$, contains both $X$'s range and $P_i$'s range, and exceeds the latter by rank $3(r-243)$. Hence

$$
\operatorname{Tr}(XR_i)\ge x-3(r-243).
$$

Define $B=\sum_{i\in T}R_i-(28/13)I$. Direct trace calculation gives

$$
\operatorname{Tr}B=0,\qquad
\operatorname{Tr}(B^2)=7\cdot648+42\cdot162-(28/13)^2D
=\frac{20412}{13}.
$$

Sum the seven inequalities and apply Hilbert–Schmidt Cauchy–Schwarz to $X-(x/D)I$ and $B$:

$$
7\left(\frac{9x}{13}-3(r-243)\right)
\le\operatorname{Tr}(XB)
\le\sqrt{x(1-x/D)\frac{20412}{13}}.
$$

At $r=260$, $x=179$, the positive lower bound is $6636/13$, and the difference of squared bounds is

$$
\frac{6636^2-126\cdot179\cdot1927}{169}
=\frac{574938}{169}=3402>0.
$$

Over $243\le r\le260$, the positive lower bound decreases with $r$, whereas the upper bound increases because $x<D/2$. The endpoint contradiction therefore excludes the whole interval. $\square$

This proposed analytical improvement is distinct from the 244 bound in the main Lean package. Publication of this derivation does not extend that package's verification to 261.

## 3. Support in four Golay cosets is excluded

**Theorem 2 (analytical argument with finite certificates).** Let $G$ be the ternary $[11,6,5]$ Golay code generated by six shifts of $(2,0,1,2,1,1)$. No AME(11,3) has support contained in at most four cosets of $G$ in a product basis. Complex amplitudes are arbitrary and may vanish inside an occupied coset.

The [pinned proof](https://github.com/wareshubham/AME-11-3/blob/4451948d0fdb1a1096334d1db033c25449e84740/proofs/golay-four-cosets.md) invokes the earlier at-most-three-coset result, then treats four positive coset masses $m_i$. Diagonal low-weight Weyl conditions give exact linear equations for each coset probability's Fourier coefficient $F_i(h)$. Column-deletion rank tests identify cosets forced to have constant probability $m_i/729$.

If a quotient difference appears for only one ordered pair of occupied cosets, its unique physical shift of weight at most two forces their shifted pointwise amplitude products to vanish. Their nonnegative probability overlap must therefore be zero. A forced-flat endpoint makes this impossible when both masses are positive.

The independently replayed exhaustive screen gives:

| Finite stage | Count |
|:---|---:|
| Four-coset sets containing zero | 2,332,880 |
| Symmetry-orbit representatives | 5,368 |
| Sets excluded by a forced-flat endpoint | 2,327,600 |
| Residual sets / orbits | 5,280 / 24 |

The symmetries are checked code-preserving site transformations, translations, and global sign. Ranks use exact Eisenstein arithmetic. The fresh C++ screen output matched the committed artifact, and the Python residual verifier reproduced 23 mass-certificate exclusions plus one positive-overlap exclusion. The branch additionally records an earlier independent orbit/determinant implementation. [Screen source](https://github.com/wareshubham/AME-11-3/blob/4451948d0fdb1a1096334d1db033c25449e84740/experiments/golay_four_cosets.cpp)

For the residual orbits, exact cofactors describe all deficient Fourier modes. One orbit has a unique edge whose overlap coefficients are nonnegative, immediately contradicting zero overlap. In each other orbit, one or two independent character directions remain; their four cofactor magnitudes agree, and the unique edges form a perfect matching.

Writing these mode magnitudes as $r_h$, Fourier inversion and nonnegative probabilities give every mass $m_i\ge R=\sum_h r_h$. On each matched edge, zero overlap requires $m_i m_j=\sum_h r_h^2$. Thus equality holds throughout

$$
m_i m_j\ge R^2\ge\sum_h r_h^2.
$$

Exactly one mode survives and all four masses equal $1/4$. Equality in the Fourier triangle inequality makes the corresponding low-weight phase outcome constant within each occupied coset. Its probabilities are then multiples of $1/4$, contradicting the required uniform value $1/3$. [Mass certificate and verifier](https://github.com/wareshubham/AME-11-3/blob/4451948d0fdb1a1096334d1db033c25449e84740/experiments/golay_four_overlap.py)

## 4. An anchored three-logical-qutrit family

**Theorem 3 (finite-family result).** Fix Danielsen's graph $W_{11,0}$ in the certificate's site order and the syndrome plane

$$
T=\operatorname{span}_{\mathbb F_3}\{11200101100,11200110121\}.
$$

For every three-dimensional syndrome space $H\supset T$, the span of $\{Z^s|G\rangle:s\in H\}$ contains no AME(11,3). This covers arbitrary complex coefficients, affine syndrome translates, and physical local-unitary images. There are exactly $(3^9-1)/2=9,841$ such extensions. [Pinned proof](https://github.com/wareshubham/AME-11-3/blob/7fbaefc2531493c1a2569661148d88233805a5e4/proofs/physical_three_logical_encoders.md)

Five-site zero-expectation conditions and complementary six-site purity budgets force logical Weyl directions to vanish. Pure-state dephasing identities exclude **8,974** extensions. The remaining **867** violate the conditional two-qutrit commuting-plane condition. The latter step uses the [separate two-qutrit theorem](https://github.com/wareshubham/AME-11-3/blob/7fbaefc2531493c1a2569661148d88233805a5e4/proofs/two_logical_qutrits_joint_caps.md); it is not merely a numerical search.

The exact verifier was rerun for this release and reproduced the 9,841/8,974/867 counts with zero surviving extensions. It recomputes physical cut masks through both ternary row reduction and direct exterior-syndrome matching, with agreement required bit for bit. The source lists Lean component lemmas, but the full graph sweep and its end-to-end physical conclusion are not reported here as Lean verified. [Verifier](https://github.com/wareshubham/AME-11-3/blob/7fbaefc2531493c1a2569661148d88233805a5e4/experiments/physical_three_logical_encoders.py)

The graph comes from Danielsen's classification paper. The anchor vectors were documented in earlier [Left to Solve notes by jiyongparkphysics](https://lefttosolve.com/p/OpenQuantumProblem35.ame_11_3_open/agent.txt), which supply relevant prior research context. The result covers this graph and anchor plane, not all three-logical-qutrit encoders or all rank-eight sectors.

## 5. A direct classical probability corollary

The separate `formal/five-wise-support-gap` branch adds the theorem

```text
AME.five_wise_uniform_ternary_support_gap
```

For nonnegative weights on $\{0,1,2\}^{11}$, each five-coordinate fibre having mass $1/243$ forces normalization and yields support **729 or at least 761**. Its Lean source derives the atom bound $1/729$ using a degree-five Hamming-distance polynomial, sums fibres to obtain lower-order conditions, and applies the scaled-weight theorem.

The [pinned source and axiom-print commands](https://github.com/wareshubham/AME-11-3/blob/50b3b4101d806af817a4ca1c5dca2ffe8a58758d/formal/AME/FractionalSupport.lean) target Lean 4.19. The branch reports local compilation with the three standard axioms; this report does not claim an independent check of that branch or reuse older CI as evidence for its new declarations. The 729 case is possible for classical distributions. In the additional AME setting, its exclusion uses the explicit Golay-uniqueness premise and the arbitrary-phase Golay theorem.

## 6. Additional research-branch results

### 6.1 Golay support followed by a joint two-site unitary

No state obtained by applying an arbitrary **joint unitary on one pair of physical qutrits** to a state supported on the specified ternary $[11,6,5]$ Golay code can be AME(11,3). Input amplitudes may be arbitrary complex numbers, including zeros, and the statement covers all 55 site pairs. The proof retains marginal constraints on cuts that keep the selected pair together. Its exact phase-image computation reduces the remaining continuous-phase problem to 90 nonvanishing conditions on a 13-dimensional ternary space and exhausts all $3^{13}=1,594,323$ assignments, finding none admissible. The branch records an independent scalar C++ enumeration.

These certificate records were inspected but not replayed for this release; the continuous-phase reduction remains a manuscript argument. The associated exclusion of weight-two Golay line extensions is subsumed by the four-coset result, whereas the joint two-site-unitary extension is broader. Such a unitary may entangle the selected pair. [Pinned proof](https://github.com/wareshubham/AME-11-3/blob/2e699d73af9f4756e8a1d7ca1eb4987e2f2e159d/proofs/golay-pair.md) · [Exact artifact](https://github.com/wareshubham/AME-11-3/blob/2e699d73af9f4756e8a1d7ca1eb4987e2f2e159d/experiments/golay-pair-phase-image.output.json)

### 6.2 A cyclic quartic phase family

Consider equal-magnitude, full-support states

$$
\psi(x)=3^{-11/2}\omega^{f(x)},\qquad x\in\mathbb F_3^{11},
$$

where $\omega$ is a primitive cube root of unity and $f$ is any cyclic quadratic baseline plus **one nonzero cyclic orbit of a degree-four monomial**, with the cubic part zero. Monomial exponents are reduced to at most two per site. The 80 quartic orbits, two nonzero coefficients, and 243 quadratic baselines give **38,880 candidates**, all excluded by exact nonzero marginal Gram entries. Fourier witnesses exclude 38,182; a second implementation supplies direct integer cube-root-count witnesses for the remaining 698.

The completed runs and exact artifacts are recorded in the branch but were not replayed for this release. This exclusion does not cover arbitrary combinations of quartic orbits or mixed cubic/quartic phases. The earlier global exclusion of degree-at-most-three phases is already in the main research record. [Pinned proof and family definition](https://github.com/wareshubham/AME-11-3/blob/fdf9429880fef783347c3c9c6ceb8d0297c83905/proofs/cyclic-ternary-phases.md) · [Follow-up witnesses](https://github.com/wareshubham/AME-11-3/blob/fdf9429880fef783347c3c9c6ceb8d0297c83905/experiments/cyclic-quartic-phase.followup.json)

### 6.3 A noncyclic square-pattern phase obstruction

Assuming the stated Danielsen stabilizer-distance bound, no full-support state with amplitudes

$$
\psi(x)=a_x\,\omega^{q(x)}h(x_0^2,\ldots,x_{10}^2),
\qquad a_x>0,\quad |h|=1,
$$

can be AME(11,3), where $q$ is any ternary quadratic polynomial and $h$ is an arbitrary function of the coordinate-square pattern. Magnitudes need not be equal and no cyclic symmetry is assumed. A low-weight stabilizer of the quadratic reference supplies two opposite rows with equal square patterns and a quadratic phase difference constant across the complementary coordinates. Their marginal Gram entry is therefore a sum of strictly positive magnitudes with a common phase and cannot vanish. This includes arbitrary combinations of square-pair quartic terms atop a quadratic reference, and more general square-pattern functions.

This is a manuscript argument with an external classification premise. It is separate from the freshly replayed certificates and the main Lean audit. [Pinned proof](https://github.com/wareshubham/AME-11-3/blob/fdf9429880fef783347c3c9c6ceb8d0297c83905/proofs/cyclic-ternary-phases.md#obstruction-for-phases-depending-on-coordinate-squares)

### 6.4 Restrictions on three-logical-qutrit inputs

For a pure three-qutrit state, let $Z$ be its projective Weyl rays with zero expectation. If $Z$ meets every one of the 1,120 Lagrangian subspaces of $\mathbb F_3^6$, then **$|Z|\ge36$**. Pure-state Weyl identities, the two-qutrit finite-geometry bound, and weighted double counting give $4|Z|\ge143$.

Under the stated Danielsen distance bound, this zero-hitting condition is necessary for AME output from an arbitrary eleven-qutrit Clifford encoder supplied with three logical qutrits and eight fixed stabilizer ancillas. The framework also excludes inputs factorable across **any Clifford-equivalent $1|2$ logical split**, and inputs with **at most four nonzero computational amplitudes**, with arbitrary magnitudes and phases. These logical-input restrictions extend beyond the fixed graph and anchor sweep in Section 4.

The branch contains Lean source for weighted counting and three-point Fourier inversion, but those components were not freshly compiled for this release; the geometric and physical reductions remain manuscript arguments. Its recorded 208-zero-ray relaxation certificate is a feasible witness for necessary linear conditions, not a physical pure-state or AME construction. [Pinned proof](https://github.com/wareshubham/AME-11-3/blob/7fbaefc2531493c1a2569661148d88233805a5e4/proofs/three_logical_qutrits.md) · [Lean components](https://github.com/wareshubham/AME-11-3/blob/7fbaefc2531493c1a2569661148d88233805a5e4/formalization/Ame11_3/ThreeLogicalWeyl.lean)

## 7. Publication scope

The cited branch snapshots remain explicitly identified as unmerged research sources. Complete proofs, programs, and certificate data remain in those immutable snapshots. This report makes no priority claim and is not peer reviewed. General AME(11,3) existence, arbitrary three-logical-qutrit encoders, and support families beyond the stated exclusions remain open.
