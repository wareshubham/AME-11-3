# Structural Obstructions to Absolutely Maximally Entangled States

### The AME(11,3) research programme

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Public research repository · 29 November 2026

[![Fractional-support CI](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-formal.yml/badge.svg)](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-formal.yml)

---

## Abstract

The existence of an absolutely maximally entangled pure state of eleven qutrits, AME(11,3), is the central question of this project. Our approach develops structural restrictions on hypothetical states, exact computational certificates, and machine-checked mathematical proofs. The public reports cover support gaps, conditional Schmidt spaces, quantitative Pauli-sector bounds, tensor border rank, and specified Golay and graph-encoding families. Each report identifies its hypotheses and verification evidence. These results restrict candidate states but do not settle the unrestricted problem.

**Research status:** open. No construction or universal impossibility proof is established. Repository notes are not peer-reviewed journal articles. [Public problem and research discussion](https://lefttosolve.com/p/OpenQuantumProblem35.ame_11_3_open).

## 1. Publications

| No. | Technical manuscript | Verification |
|:---|:---|:---|
| FS-01 | **A fractional-support gap for finite t-wise uniform distributions** (v1.1, 2026). [Read](publications/fractional-support-gap.md) · [PDF](publications/fractional-support-gap.pdf) · [LaTeX](publications/fractional-support-gap.tex) | Lean-verified scaled-weight theorem and ternary specialization |
| CS-02 | **A conditional stabilizer obstruction for absolutely maximally entangled qutrit states** (v1.1, 2026). [Read](publications/conditional-stabilizer.md) · [PDF](publications/conditional-stabilizer.pdf) · [LaTeX](publications/conditional-stabilizer.tex) | General analytical reduction; eleven-qutrit corollary formalized with an explicit Danielsen premise |
| FR-03 | **Formal structural constraints for AME(11,3)** (v1.0, 2026). [Read](publications/formal-results-update.md) · [PDF](publications/formal-results-update.pdf) · [LaTeX](publications/formal-results-update.tex) | Independent Lean 4.33.1 rebuild and 134-declaration axiom audit; classification premises explicit |
| BR-04 | **Additional structural obstructions for AME(11,3)** (v1.0, 2026). [Read](publications/research-branch-results.md) · [PDF](publications/research-branch-results.pdf) · [LaTeX](publications/research-branch-results.tex) | Analytical border rank ≥261; two freshly replayed finite certificates; other branch results graded separately |

The notes give theorem statements, proofs, limitations, references and reproducibility information. The named contribution credit includes ChatGPT 6.2 as an AI contributor, not an accountable academic author. The [29 November verification record](publications/verification-2026-11-29.txt) records source snapshots, commands, outcomes, and certificate checksums.

## 2. Problem statement

A normalized pure state $|\psi\rangle\in(\mathbb C^3)^{\otimes11}$ is AME(11,3) if for every five-site subset $S$,

$$
\operatorname{Tr}_{S^c}(|\psi\rangle\langle\psi|)=\frac{I_{243}}{243}.
$$

There are $\binom{11}{5}=462$ cuts and $3^{11}=177147$ complex coefficients. The aim is to construct such a state or prove that none exists.

## 3. Principal results

**Theorem A (fractional support; formally verified under scaled-weight hypotheses).** For a $t$-wise uniform law on $n$ coordinates over a finite nonempty alphabet of size $q$, with $0\le t\le n$ and every atom at most $1/(mq^t)$, where $m$ is a positive integer, its support size satisfies

$$
N=mq^t\quad\text{or}\quad N\ge mq^t+2^t.
$$

For eleven ternary coordinates with five-wise uniformity, the atom bound $1/729$ gives $N=729$ or $N\ge761$. The new `lean/` package derives this dichotomy directly from the physical AME condition, in every orthonormal product basis. Excluding the 729 case additionally uses an explicit Golay-uniqueness premise and Ansh Mishra's imported arbitrary-phase Golay theorem. [FR-03, §2](publications/formal-results-update.md#2-support-gap-and-the-761-term-boundary)

**Theorem B (conditional stabilizer; analytical).** If an AME state on an odd number of qutrits has a stabilizer ray in a one-site conditional Schmidt space, a stabilizer AME state with the same parameters exists. Applying Danielsen's length-eleven classification excludes such rays for a hypothetical AME(11,3).

The eleven-qutrit exclusion is now formalized in `lean/`, with `DanielsenDistanceBound` an explicit theorem argument. The general odd-length reduction and its local-unitary extension remain analytical statements. [CS-02](publications/conditional-stabilizer.md) · [FR-03, §4](publications/formal-results-update.md#4-conditional-schmidt-spaces-and-phase-families)

## 4. Research results and scope

| Result | Evidence on main | Scope |
|:---|:---|:---|
| Fractional-support gap | [Lean source](formal/AME/FractionalSupport.lean) | General finite-weight theorem |
| 729-or-761 support dichotomy | [Lean source](lean/AME113Results/SupportGap.lean), [product bases](lean/AME113Results/ProductBases.lean) | Directly from AME, in every orthonormal product basis; no classification premise |
| Necessary structure at support 761 | [Lean source](lean/AME113Results/SupportGap.lean) | Intermediate probabilities lie over a six-site binary box; parity structure concerns the deficit marginal |
| Conditional stabilizer exclusion | [Proof](proofs/conditional-stabilizer.md), [Lean](lean/AME113Results/ConditionalStabilizer.lean) | Every one-site Schmidt space, assuming Danielsen's classification |
| Rank-nine Pauli exclusion | [Proof](proofs/rank-nine-overlap.md), [Lean](lean/AME113Results/RankNineJoint.lean) | Physical sector mass strictly below 274/275, assuming Danielsen's classification |
| Rank-eight exclusion | [Proof](proofs/rank-eight-cosets.md), [Lean](lean/AME113Results/RankEightGraph.lean) | Every joint eigenspace of eleven specified graph subcodes |
| Tensor border rank at least 244 | [Proof](proofs/product-border-rank.md), [Lean](lean/AME113Results/BorderRankAME.lean) | Unrestricted complex product decompositions |
| Arbitrary phases on Golay support | [Proof](proofs/golay-continuous.md), [imported Lean result](lean/AME113/GolayMain.lean) | Prior theorem credited to Ansh Mishra; see the [priority audit](literature/lean-results-priority.md) |
| Three-branch relaxation | [Experiment](proofs/grouped-branches.md) | Feasible necessary-condition relaxation |

The Weyl zero-pattern research is also on `main`. Its exact joint-cap
certificate independently excludes two-logical-qutrit Clifford encodings.
[Derivation and verifier](proofs/two_logical_qutrits_joint_caps.md)

### Results on research branches

[BR-04](publications/research-branch-results.md) publishes immutable source links and proof details for the newer branch results. The report is on `main`; the research implementations remain at their cited branch commits.

| Result | Evidence in this release | Boundary |
|:---|:---|:---|
| Complex border rank at least 261 | Analytical proof; rational inequalities replayed | The separately formalized bound is 244 |
| Support contained in at most four ternary Golay cosets excluded | Exact finite screen and residual-mass certificates replayed | Arbitrary complex amplitudes and holes within that specified coset family |
| 9,841 anchored three-logical-qutrit encoder spaces excluded | Exact GF(3) verifier replayed; zero survivors | One recorded graph and fixed two-dimensional anchor; affine translates and physical local-unitary images included |
| Direct five-wise-uniform classical support dichotomy | Lean 4.19 branch source and reported local audit | That branch build was not independently repeated in this release |

The report also indexes narrower phase-family and logical-input results. Feasible moment, PPT, or Weyl relaxations are recorded as limitations of those tests, not as constructions or universal impossibility proofs.

## 5. Formal verification

The `formal/` package checks `AME.fractional_support_gap` and `AME.ternary_support_gap`. Lean 4.19.0 and mathlib v4.19.0 are pinned. Its successful compiler logs report only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx`. The badge above refers to this package.

- [Verified source commit](https://github.com/wareshubham/AME-11-3/blob/f2459d5c0acff8b554b4399e83e53856f60fcbdb/formal/AME/FractionalSupport.lean)
- [Successful main-branch verification](https://github.com/wareshubham/AME-11-3/actions/runs/46261256665)
- [Formalization instructions](formal/README.md)

The separate Lean 4.33.1 package in `lean/` checks the physical rank-nine and rank-eight
results, the border-rank bound, the support-761 equality conditions, the
conditional stabilizer exclusion, and the affine quadratic phase-mask
exclusions. [Build instructions](lean/README.md) ·
[Results and open items](proofs/lean-results.md) · [Priority audit](literature/lean-results-priority.md)

Its audit selects **134 declarations: 126 in `AME113Results` and eight imported declarations**. This is not a count of 134 new theorems. The [release verification record](publications/verification-2026-11-29.txt) records the successful independent rebuild and all 134 axiom checks on unchanged sources. `DanielsenDistanceBound` and `DelsarteGoethalsUniqueness` remain explicit mathematical hypotheses wherever used; a standard-axiom audit does not prove those classifications. The third package, `formalization/`, also pins Lean 4.19 and has its own scope.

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
| [lean/](lean/) · [formalization/](formalization/) | Physical-result formalization and logical-certificate package |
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
