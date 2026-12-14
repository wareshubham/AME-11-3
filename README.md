# Structural Obstructions to Absolutely Maximally Entangled States

### The AME(11,3) research programme

**Shubham Ware · ChatGPT 6.2 (AI contributor)**  
Public research repository · 14 December 2026

**Research paused.** [Start here to continue the investigation](START_HERE.md) · [Evidence index](ARCHIVE.md) · [Cite this archive](CITATION.cff)

The last sampled reflection check excludes an extension of one rational assignment. The free extension question and unrestricted AME(11,3) existence remain open.

[![Fractional-support CI](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-formal.yml/badge.svg)](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-formal.yml)
[![Lean research proofs](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-research.yml/badge.svg)](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-research.yml)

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
| AS-05 | **Antisymmetric contractions and conditional purity bounds for AME(11,3)** (v1.1, 2026). [Read](publications/conditional-antisymmetric.md) · [PDF](publications/conditional-antisymmetric.pdf) · [LaTeX](publications/conditional-antisymmetric.tex) | Physical conditional purity interval and Haar mean formalized in Lean from `IsAME` |
| NC-06 | **A quantitative density bound for noncommuting AME parent projectors** (v1.1, 2026). [Read](publications/robust-noncommutation.md) · [PDF](publications/robust-noncommutation.pdf) · [LaTeX](publications/robust-noncommutation.tex) | Complete physical Lean proof of the 303-edge theorem from `IsAME` and the explicit Danielsen classification premise |
| PG-07 | **A strict upper bound on the positive gap of the AME(11,3) parent Hamiltonian** (v1.1, 2026). [Read](publications/parent-positive-gap.md) · [PDF](publications/parent-positive-gap.pdf) · [LaTeX](publications/parent-positive-gap.tex) | Complete physical Lean proof from `IsAME`, including the actual least positive eigenvalue |
| TP-08 | **Complete exclusion of twelfth-root logical phases in eleven-qutrit Clifford encoders** (v1.0, 2026). [Read](publications/twelfth-root-exclusion.md) · [PDF](publications/twelfth-root-exclusion.pdf) · [LaTeX](publications/twelfth-root-exclusion.tex) | Analytical and exact computational exclusion; Lean-verified norm bound for arbitrary sums of 27 twelfth roots; final exhaustive sign check freshly replayed |
| FE-09 | **Finite spectral bounds, prediction losses and a reflection obstruction for AME(11,3)** (v1.0, 2026). [Read](publications/finite-erasure-bounds.md) · [PDF](publications/finite-erasure-bounds.pdf) · [LaTeX](publications/finite-erasure-bounds.tex) | [33 Lean declarations and exact replay](publications/verification-december.md). Physical reductions and raw diagram identification have separate evidence. |

The notes give theorem statements, proofs, limitations, references and reproducibility information. The named contribution credit includes ChatGPT 6.2 as an AI contributor, not an accountable academic author. The [29 November verification record](publications/verification-2026-11-29.txt) records source snapshots, commands, outcomes, and certificate checksums.

**30 November physical formalization update.** AS-05 now has a complete Lean proof of its physical conditional purity interval and Haar mean, including every site and every product basis. Its final theorems take the actual `IsAME` condition and derive the tensor identities and invariant-measure moments. PG-07 also has a complete physical Lean proof of the actual positive spectral gap. NC-06 now also has a complete physical Lean proof of the 303-edge noncommutation bound, with `DanielsenDistanceBound` explicit. The full TP-08 finite coverage remains in progress; the exact boundaries are listed in the [formalization coverage manifest](publications/formalization-coverage-2026-11-30.json). The [new verification record](publications/verification-2026-11-30.txt) and [hosted declaration audit](publications/hosted-axiom-audit-2026-11-30.json) accompany the source and PDF documents.

## 2. Problem statement

A normalized pure state $|\psi\rangle\in(\mathbb C^3)^{\otimes11}$ is AME(11,3) if for every five-site subset $S$,

$$
\operatorname{Tr}_{S^c}(|\psi\rangle\langle\psi|)=\frac{I_{243}}{243}.
$$

Does a single pure state satisfy all $\binom{11}{5}=462$ identities simultaneously? The question ranges over every normalized vector of $3^{11}=177147$ complex amplitudes. [Full problem definition](PROBLEM.md)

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

### Integrated research results

[BR-04](publications/research-branch-results.md) preserves the 29 November source snapshots and verification status. On 30 November, all 52 non-main branch heads were integrated into `main`, preserving their histories and all 359 branch-tip experiment records. The integration resolved the independent Weyl-checker name collision by retaining both implementations. [Integration audit](results/branch-integration-2026-11-30.json) · [Merge commit](https://github.com/wareshubham/AME-11-3/commit/7c230449a028a8cc69ddcb5553f74c2995be58ed).

**1 December integration.** All 54 non-main branch heads observed in the latest check are included in `main`. The two outstanding branches added seven four-copy research commits and one higher-memory solver record. Both final four-copy certificate checks were freshly replayed, and all 12 existing evaluator and algebraic-verifier unit tests passed. The integration retains all 421 experiment records and 48 uniquely identified queue entries. [Integration and verification audit](results/branch-integration-2026-12-01.json).

The [four-copy profile certificate](proofs/four_copy_profile_effects.md) proves feasibility of its stated necessary-condition relaxation. The [higher-memory unrestricted solver run](results/unrestricted-amplitudes-high-memory-2026-11-30.md) returned `unknown` because of memory exhaustion. Neither result settles AME(11,3). Subsequent work on `main` [excludes three aggregate laws](results/four-copy-outer-fourth-retry-2026-12-01.md) and [relates zero cubic endpoints to six-qutrit erasure codes](proofs/zero-cubic-erasure-code.md); the unrestricted question remains open.

| Result | Evidence in this release | Boundary |
|:---|:---|:---|
| Complex border rank at least 261 | Analytical proof; rational inequalities replayed | The separately formalized bound is 244 |
| Support contained in at most four ternary Golay cosets excluded | Exact finite screen and residual-mass certificates replayed | Arbitrary complex amplitudes and holes within that specified coset family |
| 9,841 anchored three-logical-qutrit encoder spaces excluded | Exact GF(3) verifier replayed; zero survivors | One recorded graph and fixed two-dimensional anchor; affine translates and physical local-unitary images included |
| Direct five-wise-uniform classical support dichotomy | Lean 4.19 branch source and reported local audit | That branch build was not independently repeated in this release |

The 30 November reports add four quantified results:

| Report | Main result | Verified mathematical core |
|:---|:---|:---|
| [AS-05](publications/conditional-antisymmetric.md) | Average conditional five-cut purity defect in $[3/7,4/7]$, Haar mean $1/2$ | Physical interval and Haar mean proved from `IsAME`, for every site and product basis |
| [NC-06](publications/robust-noncommutation.md) | At least 303 of 1,386 parent-projector pairs exceed commutator square $2/125423842527$ | Complete physical theorem: actual marginal projectors, common Weyl rounding, constructed sectors and shortening ranks, support bound 159 and 303-edge count; Danielsen premise explicit |
| [PG-07](publications/parent-positive-gap.md) | Positive parent-Hamiltonian gap **upper bound** $\Delta<245/526$, for any ground-space dimension | Complete physical gap theorem from `IsAME`: ground sectors, shadow ranks, Weyl trials and actual positive spectrum |
| [TP-08](publications/twelfth-root-exclusion.md) | Specified full-support equal-magnitude twelfth-root Clifford family has a cut defect at least $2/531441$ | Exact cyclotomic norm separation; final 67,108,864-assignment sweep independently replayed outside Lean |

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

Its 29 November audit selected **134 declarations: 126 in `AME113Results` and eight imported declarations**. This is not a count of 134 new theorems. The [release verification record](publications/verification-2026-11-29.txt) records the successful independent rebuild and all 134 axiom checks on unchanged sources. `DanielsenDistanceBound` and `DelsarteGoethalsUniqueness` remain explicit mathematical hypotheses wherever used; a standard-axiom audit does not prove those classifications. The third package, `formalization/`, also pins Lean 4.19 and has its own scope.

The 30 November additions introduce five Lean modules and audit all **53 new public declarations**, bringing the selected audit to **187 declarations**. These are supporting results and interface theorems, not 53 new physical AME theorems. The unchanged `check.sh` gate builds the package, scans all 79 project Lean source files, and checks the declared axiom dependencies. [30 November verification](publications/verification-2026-11-30.txt) · [Automatic main-branch Lean check](https://github.com/wareshubham/AME-11-3/actions/workflows/lean-research.yml).

The [hosted full-package run](https://github.com/wareshubham/AME-11-3/actions/runs/46477392581) **passed**, including all **187 selected declaration audits** and the **79-file source scan**. All 53 new declarations also passed separate local strict builds and axiom checks. The [hosted declaration audit](publications/hosted-axiom-audit-2026-11-30.json) records the complete list and source hashes. Earlier local attempts terminated with exit 137 in an unchanged older certificate; those attempts remain in the verification record. The [publication receipt](publications/publication-record-2026-11-30.json) records the successful Lean and PDF workflows and exact source commits.

The physical extensions now prove **AS-05, NC-06 and PG-07 completely from their stated physical hypotheses**. AS-05 and PG-07 take `IsAME`; NC-06 additionally retains the explicit `DanielsenDistanceBound` classification premise. Their targeted strict builds and final declaration audits passed with only standard Lean axioms. AS-05 includes every conditioned site, product basis and the Haar mean; PG-07 includes the actual ground space, sector bounds, Weyl trials and least positive eigenvalue. NC-06 constructs the physical product parities, proves common-basis Weyl rounding, derives the rank caps from actual sector masses and subsystem Parseval, and counts at least 303 physical noncommuting edges. Its final entry point is [ParentNoncommutationComplete.lean](lean/AME113Results/ParentNoncommutationComplete.lean). Full TP-08 finite coverage remains in progress. [Physical verification](publications/verification-physical-2026-11-30.txt) · [Exact theorem and source audit](publications/physical-axiom-audit-2026-11-30.json).

**Unrestricted research update.** The frozen four-copy aggregate model has exact outer fourth-moment minimum $v=1/6$. The minimizing law has no detailed lift. The full-amplitude fixed-cut construction test evaluated all 462 cuts and reached a worst defect of 0.24884. The amplitude moment hierarchy now has exact certificate controls. The unrestricted existence question remains open. [Aggregate proof](results/four-copy-outer-lower-endpoint-2026-12-01.md) · [Common four-copy model](results/four-copy-common-law-2026-12-01.md) · [Construction test](results/unrestricted-stiefel-2026-12-01.md) · [Moment hierarchy](research/ame-moment-hierarchy.md)

**Ten-qutrit erasure route.** A rank-three encoding search lowered the worst five-cut defect to 0.19962 over all 462 cuts. The proof gives an exact code-projector formulation and excludes pure linear CSS encodings. An exact graph screen exhausted arbitrary reference couplings for the Dahbi physical graphs within two changed edges. [Derivation](proofs/ten-qutrit-erasure-encoding.md) · [Experiments](results/ten-qutrit-erasure-code-2026-12-03.md)

**November hosted research check.** [Run 46527469081](https://github.com/wareshubham/AME-11-3/actions/runs/46527469081), completed on 30 November at 22:46 UTC, passed the full build, scanned 225 project Lean source files, and audited 208 selected declarations. The `lean/` sources are unchanged in the 1 December branch integration. The two newly integrated four-copy modules belong to the separate Lean 4.19 `formalization/` package; they received a source review and shortcut scan, but were not freshly compiled during this integration because a local Lean toolchain was unavailable and the package has no automatic workflow. Their build status is distinct from the successful `lean/` research check.

~~~sh
cd formal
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

## Research workflow

[AGENTS.md](AGENTS.md) directs future research, formalization and publication work to synchronize with, commit on, and push to `main`. Concurrent changes must be reconciled and other workers' results retained; force-pushing `main` is prohibited.
