# Complete Exclusion of Twelfth-Root Logical Phases in Eleven-Qutrit Clifford Encoders

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Technical report **TP-08**, version **1.0** · **30 November 2026**

[PDF document](twelfth-root-exclusion.pdf) · [LaTeX source](twelfth-root-exclusion.tex)

## Abstract

We exclude eleven-qutrit Clifford encodings of a full-support, equal-magnitude three-qutrit logical state whose relative computational phases are twelfth roots of unity, together with eight fixed stabilizer ancillas. Some five-site marginal has normalized purity defect at least $2/531441$, and the conclusion is invariant under physical local unitaries. The proof combines finite affine-orbit reductions with an exact exhaustive sign certificate and the length-eleven stabilizer distance classification. An independent final sweep reproduces all 67,108,864 anchored high-bit assignments and finds zero blockers. The companion Lean development verifies the integer-coordinate norm argument underlying the quantitative defect bound. The finite orbit and sign exhaustion, the encoding transport, and the physical purity bridge are not certified by the Lean kernel in this release. This is a finite-family exclusion, not a general AME(11,3) impossibility result.

**Keywords:** twelfth roots of unity; Clifford encoding; qutrits; Weyl support; exact certificates; Lean.

## Setting and scope

The input family has all 27 logical amplitudes nonzero with the same magnitude. It consists of vectors

$$27^{-1/2}\sum_{x\in\mathbb F_3^3}\omega^{f(x)}i^{h(x)}|x\rangle,$$

where $f$ is ternary and $h$ is defined modulo four. The encoding may be any eleven-qutrit Clifford unitary acting on this input and eight fixed stabilizer ancillas. Arbitrary physical local unitaries may follow the encoding. The classification premise is Danielsen's length-eleven distance bound [5]. Arbitrary amplitudes, zeros in logical support, non-twelfth-root phases, and general non-Clifford encoders are outside the stated family.

## Main result and proof

**Theorem 1 (main statement).** Let the input to an eleven-qutrit Clifford encoder consist of eight fixed stabilizer ancillas and an equal-magnitude pure state on three logical qutrits. If all 27 relative computational phases of the logical state are twelfth roots of unity, the output has some five-site marginal $\rho_S$ with normalized purity defect

$$
3^5\operatorname{Tr}(\rho_S^2)-1\ \ge\ \frac{2}{531441}.
$$

In particular the output cannot be AME(11,3). The result also holds after arbitrary physical local unitaries.

### Coverage of the phase family

Use logical coefficients $27^{-1/2}\omega^{f(x)}i^{h(x)}$, with $\omega=e^{2\pi i/3}$, $f:\mathbb F_3^3\to\mathbb F_3$ and $h:\mathbb F_3^3\to\mathbb Z/4$. Each twelfth root has this factorization. A common phase fixes $h(0)=0$. Ternary quadratics and affine pullbacks permute the 729 symmetric logical Weyl graphs, so the previous orbit classifications apply to $f$. The first-order modulo-two reduction, the sixth-root result, and the next-bit exclusion certificates leave exactly one possible low mask for each of ternary representatives 112 and 224. These are complex conjugate cases because the ternary representatives are negatives and $-h$ has the same low bits as $h$. Conjugation sends each graph $b=Aa$ to $b=-Aa$. [Previous coverage and conjugation](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/proofs/three_logical_twelfth_root_orbits.md)

Take representative 112 and the anchored low mask 64444254. Write $h=\ell+2s$, with $\ell$ fixed to this mask and $s$ the binary high mask. The Weyl numerator on ray $(a,b)$ is

$$
W_{a,b}=\sum_x \omega^{f(x)-f(x+a)+b\cdot x}
                 i^{\ell(x)-\ell(x+a)}(-1)^{s(x)+s(x+a)} .
$$

Its four integer coordinates in the basis $1,\omega,i,i\omega$ must all vanish for a zero. Their parities are independent of $s$. Graph 111 in the archived symmetric-matrix enumeration has just one ray with all four parities even, namely ray 243. A logical state blocking every graph would therefore give an exact zero on this ray.

### Exact exhaustion of the last mask

The ray translation partitions the 27 points into nine three-point cycles. Fix one high bit temporarily to zero on each cycle, choosing the origin for the cycle that contains it. The other two bits on each cycle give all four distinct relative sign patterns. For each of the $4^9$ combinations, sum the four integer coordinates above. Exact zero holds for 12,393 combinations. The eight cycles away from the origin can each be flipped as a whole without changing this ray's numerator, and these choices give every anchored lift exactly once. There are therefore $12{,}393\cdot2^8=3{,}172{,}608$ signs that could block graph 111. Testing all 729 graphs leaves zero blocking signs.

The independent checker reconstructs the symmetric matrices and the Weyl terms by pointwise exact arithmetic. It verifies the count 12,393 by convolution of nine distributions on $\mathbb Z^4$. It then sweeps all $2^{26}=67{,}108{,}864$ anchored high masks in a separate implementation using signed-coordinate masks. This confirms the 3,172,608 signs that block graph 111 and rejects them all. The audit records 24 different graphs that supply nonzero expectations on every one of their rays for at least one of the rejected masks. [Line certificate](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/experiments/r05k-logical-twelfth-root-final.output.json) · [Independent sweep](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/experiments/r05k-logical-twelfth-root-final.audit.json) · [Registered run](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/experiments/r05k-logical-twelfth-root-final.manifest.json)

### From a logical graph to the physical defect

For a nonzero twelfth-root Weyl numerator $\alpha$, the four embeddings of $\mathbb Q(\omega,i)$ give two conjugate pairs. If $\alpha'$ represents the other pair, its integer field norm satisfies

$$
1\ \le\ |N(\alpha)|=|\alpha|^2|\alpha'|^2\ \le\ 27^2|\alpha|^2.
$$

The last bound holds because $\alpha'$ is also a sum of 27 roots of unity. Thus any nonzero logical Weyl expectation has squared modulus at least $1/27^4$ after normalization.

An all-nonzero logical Weyl graph extends with the ancilla stabilizers to a maximal isotropic group on eleven physical qutrits. The length-eleven distance classification forces a nonzero label of weight at most five in this group. The corresponding Weyl value has the modulus of its logical factor because the ancilla factor has modulus one. The Weyl basis formula for purity counts both this ray's label and its negative on a five-site set containing its support. The two terms give defect at least $2/27^4=2/531441$. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

The exclusion applies to the specified encoder and phase family. Unrestricted AME(11,3) remains open.

## Integer-coordinate norm proof

The quantitative step has a small exact algebraic proof. Write a numerator as

$$\alpha=a+b\omega+i(c+d\omega),\qquad a,b,c,d\in\mathbb Z,$$

with $\omega=(-1+i\sqrt3)/2$, and put $\alpha'=a+b\omega-i(c+d\omega)$. Define

$$E=a^2-ab+b^2+c^2-cd+d^2,\qquad B=bc-ad.$$

Direct expansion gives $|\alpha|^2=E+\sqrt3B$, $|\alpha'|^2=E-\sqrt3B$, and hence

$$|\alpha|^2|\alpha'|^2=E^2-3B^2\in\mathbb Z.$$

If either embedding vanishes, its real and imaginary parts and the irrationality of $\sqrt3$ force $a=b=c=d=0$. A nonzero numerator therefore gives a strictly positive integer product, at least one. The conjugate embedding permutes the twelfth roots, so a numerator with 27 unit summands satisfies $|\alpha'|\le27$. Division by the logical normalization gives $|\alpha/27|^2\ge1/531441$. Counting the two nonidentity labels of a ternary Weyl ray yields the factor two in the defect bound.

## Independent computational replay

The final independent checker was rerun for this publication. It reconstructed the symmetric Weyl graphs and signed coordinates, checked the nine-line convolution, and swept every anchored high mask. It reproduced 67,108,864 assignments, 3,172,608 assignments meeting the mandatory graph-111 condition, and zero blockers. Twenty-four rejecting graph indices covered those mandatory assignments. The fresh machine-readable replay is included with the release.

This run rechecks the final sign stage and its link to the archived conjugate pair. It does not itself rerun every earlier ternary-orbit, low-bit, sixth-root and orbit-tree certificate. Those earlier reductions are retained with their individual independent verifiers and source records [2--4]. The distinction is relevant to reproducibility: a successful final sweep is not a replacement for the earlier coverage argument.

## Formal verification and its boundary

The Lean norm module proves injectivity of the four-integer complex embedding, the exact norm-product identity, positivity and integrality of that product, the 27-unit-summand triangle bound, and `normalized_expectation_lower`. It also verifies the finite-sum step counting two distinct ray labels. The companion root-sum module constructs a primitive twelfth root, proves the table is complete, and establishes the same normalized lower bound for any 27 complex numbers $u_i$ satisfying $u_i^{12}=1$ with nonzero sum. Thus the conversion from arbitrary twelfth-root summands to the integer norm argument is also formalized.

The exhaustive assertion that every permitted phase assignment has an all-nonzero Weyl graph is not a Lean theorem here. Neither the archived orbit classification nor the 67-million-assignment sign sweep is imported as a new axiom or as a trusted native decision procedure. Their correctness is supported by the analytical coverage arguments and separate exact verifiers. The Clifford-to-physical-label transport, the Danielsen classification premise and the marginal-purity identification also remain explicit dependencies of the complete exclusion. The correct status is **analytical and exact computational exclusion with a Lean-verified cyclotomic norm core**, not an end-to-end kernel verification of the family exclusion.

**Lean source:** [TwelfthRootNorm.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/TwelfthRootNorm.lean) · [TwelfthRootSums.lean](https://github.com/wareshubham/AME-11-3/blob/main/lean/AME113Results/TwelfthRootSums.lean).

The release uses Lean 4.33.1 and Mathlib commit [`0df444a3`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). The verification record reports the actual build, source-scan and declaration-audit outcomes. Standard Lean axioms are distinguished from the explicit mathematical hypotheses of each theorem. A clean axiom audit does not discharge those hypotheses. [Verification record](https://github.com/wareshubham/AME-11-3/blob/main/publications/verification-2026-11-30.txt) · [Coverage manifest](https://github.com/wareshubham/AME-11-3/blob/main/publications/formalization-coverage-2026-11-30.json).

## Reproducibility

From the repository root, run the pinned Lean package:

```sh
cd lean
lake exe cache get
bash check.sh
```

The independent final certificate replay runs from the repository root:

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Werror -mpopcnt \
  experiments/verify_logical_twelfth_root_final.cpp -o /tmp/ame-twelfth-check
python3 -B -S experiments/verify_logical_twelfth_root_final.py \
  experiments/r05j-logical-twelfth-root-orbits.output.jsonl.gz \
  experiments/r05k-logical-twelfth-root-final.output.json /tmp/ame-twelfth-check
```

The analytical source is pinned at commit [512c36bc](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/proofs/three_logical_twelfth_root_complete.md). The new formal files and publication artifacts are identified by their release commit and SHA-256 checksums in the publication record.

## Limitations and attribution

This repository technical report records a mathematical result and its current verification coverage. It has not undergone journal peer review, and no claim of academic priority is established by repository publication. Unrestricted AME(11,3) existence remains open. Shubham Ware is the human project author. ChatGPT 6.2 is credited as an AI contributor to mathematical development, formalization and writing; no institutional affiliation is asserted. Existing formal sources and their original licenses and author attributions remain intact.

## References

1. Complete twelfth-root exclusion and registered final certificate. [Source](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/proofs/three_logical_twelfth_root_complete.md).

2. Affine reduction and complete low-mask orbit coverage. [Source](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/proofs/three_logical_twelfth_root_orbits.md).

3. Next-bit exclusions. [Source](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/proofs/three_logical_dyadic_second_bits.md).

4. Sixth-root exclusion. [Source](https://github.com/wareshubham/AME-11-3/blob/512c36bc1044e2440ac6db132e1faf1ec1b59003/proofs/three_logical_sixth_root.md).

5. L. E. Danielsen, On the classification of Hermitian self-dual additive codes over GF(9), IEEE Transactions on Information Theory 58(8), 5500--5511 (2012), Section VI; arXiv:1106.2428 (2011). [Source](https://arxiv.org/abs/1106.2428).

