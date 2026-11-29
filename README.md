# Structural Obstructions to Absolutely Maximally Entangled States

### The AME(11,3) research programme

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Public research repository · 29 November 2026

[![Lean 4 verification](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-formal.yml/badge.svg)](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-formal.yml)

---

## Abstract

The existence of an absolutely maximally entangled pure state of eleven qutrits, AME(11,3), is the central question of this project. Our approach develops structural restrictions on hypothetical states, exact computational certificates, and machine-checked mathematical proofs. The current public technical notes establish a general fractional-support dichotomy and a conditional stabilizer obstruction. These results restrict broad classes of candidates but do not settle the unrestricted problem.

**Research status:** open. No construction or universal impossibility proof is established. Repository notes are not peer-reviewed journal articles.

## 1. Publications

| No. | Technical manuscript | Verification |
|:---|:---|:---|
| FS-01 | **A fractional-support gap for finite t-wise uniform distributions** (v1.1, 2026). [Read](publications/fractional-support-gap.md) · [PDF](publications/fractional-support-gap.pdf) · [LaTeX](publications/fractional-support-gap.tex) | Lean-verified scaled-weight theorem and ternary specialization |
| CS-02 | **A conditional stabilizer obstruction for absolutely maximally entangled qutrit states** (v1.0, 2026). [Read](publications/conditional-stabilizer.md) · [PDF](publications/conditional-stabilizer.pdf) · [LaTeX](publications/conditional-stabilizer.tex) | Analytical proof; Lean and independent review pending |

The notes give theorem statements, proofs, limitations, references and reproducibility information. The named contribution credit includes ChatGPT 6.2 as an AI contributor, not an accountable academic author.

## 2. Problem statement

A normalized pure state $|\psi\rangle\in(\mathbb C^3)^{\otimes11}$ is AME(11,3) if for every five-site subset $S$,

$$
\operatorname{Tr}_{S^c}(|\psi\rangle\langle\psi|)=\frac{I_{243}}{243}.
$$

There are $\binom{11}{5}=462$ cuts and $3^{11}=177147$ complex coefficients. The aim is to construct such a state or prove that none exists.

## 3. Principal results

**Theorem A (fractional support; formally verified under scaled-weight hypotheses).** For a $t$-wise uniform law on a finite alphabet of size $q$ with every atom at most $1/(mq^t)$, where $m$ is a positive integer, its support size satisfies

$$
N=mq^t\quad\text{or}\quad N\ge mq^t+2^t.
$$

For eleven ternary coordinates with five-wise uniformity, the separate atom bound $1/729$ gives $N=729$ or $N\ge761$. The separate quantum phase exclusion of the equality case is not part of this Lean verification.

**Theorem B (conditional stabilizer; analytical).** If an AME state on an odd number of qutrits has a stabilizer ray in a one-site conditional Schmidt space, a stabilizer AME state with the same parameters exists. Applying Danielsen's length-eleven classification excludes such rays for a hypothetical AME(11,3).

## 4. Research results and scope

| Result | Evidence on main | Scope |
|:---|:---|:---|
| Fractional-support gap | [Lean source](formal/AME/FractionalSupport.lean) | General finite-weight theorem |
| 729-or-761 support dichotomy | [Lean source](formal/AME/FractionalSupport.lean), [atom bound](proofs/product-overlap.md) | Scaled assumptions explicit |
| Conditional stabilizer exclusion | [Proof](proofs/conditional-stabilizer.md), [Lean](lean/AME113Results/ConditionalStabilizer.lean) | Every one-site Schmidt space, assuming Danielsen's classification |
| Rank-nine Pauli exclusion | [Proof](proofs/rank-nine-overlap.md), [Lean](lean/AME113Results/RankNineJoint.lean) | Physical sector mass strictly below 274/275, assuming Danielsen's classification |
| Rank-eight exclusion | [Proof](proofs/rank-eight-cosets.md), [Lean](lean/AME113Results/RankEightGraph.lean) | Every joint eigenspace of eleven specified graph subcodes |
| Tensor border rank at least 244 | [Proof](proofs/product-border-rank.md), [Lean](lean/AME113Results/BorderRankAME.lean) | Unrestricted complex product decompositions |
| Arbitrary phases on Golay support | [Proof](proofs/golay-continuous.md) | Computational certificate; independent review pending |
| Three-branch relaxation | [Experiment](proofs/grouped-branches.md) | Feasible necessary-condition relaxation |

The Weyl zero-pattern research is also on `main`. Its exact joint-cap
certificate independently excludes two-logical-qutrit Clifford encodings.
[Derivation and verifier](proofs/two_logical_qutrits_joint_caps.md)

## 5. Formal verification

The main Lean theorem identifiers are `AME.fractional_support_gap` and `AME.ternary_support_gap`. Lean 4.19.0 and mathlib v4.19.0 are pinned. The successful compiler logs report only standard Lean axioms (propext, Classical.choice, Quot.sound); no sorryAx.

- [Verified source commit](https://github.com/wareshubham/AME-11-3/blob/f2459d5c0acff8b554b4399e83e53856f60fcbdb/formal/AME/FractionalSupport.lean)
- [Successful main-branch verification](https://github.com/wareshubham/AME-11-3/actions/runs/46261256665)
- [Formalization instructions](formal/README.md)

The Lean 4.33.1 package checks the physical rank-nine and rank-eight
results, the border-rank bound, the support-761 equality conditions, the
conditional stabilizer exclusion, and the affine quadratic phase-mask
exclusions. [Build instructions](lean/README.md) ·
[Results and open items](proofs/lean-results.md) · [Priority audit](literature/lean-results-priority.md)

~~~sh
cd formal
lake update
lake exe cache get
lake env lean AME/FractionalSupport.lean
~~~

Formal verification proves the stated Lean propositions, not novelty or the unrestricted existence question.

## 6. Reproducibility

~~~sh
python -m pip install -r requirements.txt
python -m unittest discover -s evaluator/tests
python coordinator.py next
python coordinator.py baseline
python coordinator.py evaluate candidate.npy
python evaluator/exact.py candidate.json
~~~

The baseline tests necessary weight-enumerator conditions with exact integers. Numerical evaluation covers all cuts but cannot certify exact existence. The exact evaluator accepts sparse Eisenstein-integer amplitudes up to normalization; it is not a universal representation of states.

| Resource | Purpose |
|:---|:---|
| [proofs/](proofs/) | Mathematical derivations and scope |
| [formal/](formal/) | Lean 4 proof and build configuration |
| [publications/](publications/) | Technical manuscripts and document sources |
| [research/](research/) · [experiments/](experiments/) | Reproducible research code and manifests |
| [certificates/](certificates/) · [results/](results/) | Exact certificates and append-only logs |
| [literature/](literature/) | Bibliography and related results |
| [program.md](program.md) · [AGENTS.md](AGENTS.md) · [research_queue.json](research_queue.json) | Research procedures, review rules and priorities |

## 7. Citation and contributor disclosure

Cite the individual technical notes by title, note number, version, date and immutable commit permalink. Shubham Ware is the named human project author; ChatGPT 6.2 is credited for AI-assisted mathematical development, formalization and writing. No employer or institutional affiliation is asserted. Journal submission requires human review, confirmation of novelty, and compliance with the venue's AI authorship/disclosure policy.

The research framework is inspired by [Auto-research-agent](https://github.com/rohanarun/Auto-research-agent). It is a bounded, manually invoked experiment runner; unsuccessful searches do not establish nonexistence.

---

**Open question:** Does AME(11,3) exist?
