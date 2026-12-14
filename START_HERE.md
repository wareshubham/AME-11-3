# Continuing the AME(11,3) investigation

**Paused on 14 December 2026. The unrestricted problem remains open in this archive.** The last research commit is [a55b6ea](https://github.com/wareshubham/AME-11-3/tree/a55b6ea550b626dff16ae688aa13061897355856). Later publication commits record and check existing work. Start with the [new report](publications/finite-erasure-bounds.md), [earlier reports](README.md#1-publications) and [searchable archive index](ARCHIVE.md).

## Reproduce the stopping point

From a clean release checkout with Python 3.12, a C++17 compiler and Bash, run these commands. Use a virtual environment. The archived imports load Clarabel even on the verification path. No solver fit is invoked.

~~~sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install numpy==2.3.5 scipy==1.17.0 clarabel==0.11.1
bash publications/replay-frontier.sh
~~~

The checks rebuild the reflection and width helpers in a temporary directory. Expect 393 tightened diagonal bounds, 51 excluded sample occurrences, residual 177187327/3000000000, an exact supported positivity replay, and 36 spectral comparisons with zero failures. See [Lean and evidence instructions](publications/verification-december.md) for the separate proof check.

## Where the last two results meet

1. The [projection](experiments/joint-fourier-exact-row-projection/README.md) eliminates missing coordinates from 30,000 sampled equations at seed 113006. It gives two affine identities on the 896 retained coordinates. Keep the [row combinations](experiments/joint-fourier-exact-row-projection/result.json) when changing representations.
2. At [7676ba4](https://github.com/wareshubham/AME-11-3/commit/7676ba45f2ace047eacd21cbc45cb404b5ecd901), one [rational assignment](experiments/joint-fourier-fixed-support-positivity/result.json) satisfies both identities, 146 projected inequalities, 2,048 Fourier blocks, two erasure Grams and 303 three-copy positivity blocks. It also passes 1,897 split Grams, 32 reflection squares, 42 closures and 2,272 signed determinants using only these coordinates. The small negative numerical margin was misleading. Exact substitution settles these tests.
3. [Extending the same point](experiments/joint-supported-full-positivity/README.md) to the sampled equations and reflection closures fails. The expanded model has 65,032 coordinates. Two sufficient LP fits failed, but the decisive evidence is a [rational contradiction](experiments/joint-supported-full-positivity/obstruction.json). Read the example and its zero-based row 29 before attempting a larger fit.

The assignment stores each key as a copy count and a word, with values encoded as rational strings. Use exact fractions. For the key $(4,(0,0,0,0,0,7,7,9,9,9,j))$ write $x_j$. The three pins $j=16,17,18$ are present. The omitted $x_{23}$ must satisfy

$$1+3^{14}(x_{16}-2x_{17}-x_{18}+x_{23})=0,\qquad x_{23}\ge3^{-15}.$$

Thus $x_{16}-2x_{17}-x_{18}\le-4/3^{15}$. At the pins the row residual is strictly positive even at the minimum permitted fourth coordinate. Changing only the other 893 pins cannot repair it. The 51 occurrences need not be independent.

**First unresolved question.** Is there a *different* common assignment satisfying the supported tests and the extra equations and closures? A successor can begin with the free variables in the [supported model](experiments/joint-fourier-fixed-support-positivity/run.py), retain both projected identities and impose the displayed inequality before trying a lift. Preserve shared keys across blocks. Derive each further cut from its original row and closure, since some bounds depend on the old pins. Retest original inequalities after rational reconstruction. A feasible lift would still be a relaxation.

## What a solution must establish

The [problem](PROBLEM.md) asks for a normalized pure vector with 177,147 complex amplitudes. Each of 462 five-site reductions must equal the identity divided by 243. Smaller reductions then follow by tracing. For a negative answer the argument must cover every pure vector. No restriction on phases, symmetry, stabilizers or support is available for free.

| Route | Dependencies and limitations |
|---|---|
| Exact construction | Use the [evaluators](evaluator/) and check normalization and every marginal. The sparse exact evaluator handles a specified number ring. A numerical checkpoint alone cannot certify existence. |
| Code formulation | [Ten-qutrit encoding](proofs/ten-qutrit-erasure-encoding.md) singles out a logical qutrit. A rank-three projector needs the joint sector conditions, including the weight-six condition. The CSS obstruction and graph screens cover restricted classes. |
| Balanced erasures | [Traced-square identity](proofs/nested-partial-transpose-spectra.md) gives 462 equivalent tests on one pure tensor. [Fixed reference](proofs/fixed-reference-erasure.md) reduces to maximizing purity on a convex set with 252 tests. Purity three forces a rank-three projector. The maximization is nonconvex. |
| Spectral and moment relaxations | [Integer counts](proofs/six-copy-spectral-multiplicities.md) lead to [fractional improvements](proofs/six-copy-spectral-fractional-mass.md). Independent scalar laws need [shared erasures](proofs/collective-erasure-moment-gram.md), [child squares](proofs/erased-child-square-gram.md) and [reflection positivity](proofs/six-copy-reflection-gram.md). Even common finite moments may lack a realizing tensor. |

## Work worth preserving

- **Numerical construction.** The [polished encoding](results/ten-qutrit-erasure-code-2026-12-03.md) improved the worst defect from 0.248841 to 0.19961532273519708, with mean 0.1978968833107655 over all cuts. Reference site 4 is zero-based. The [verification](experiments/unrestricted-erasure-polish-2026-12-03/verification.json) retains the tensor checksum. The local arrays are absent from this release. The [initial run](experiments/unrestricted-erasure-code-2026-12-03.manifest.json) and [polishing parameters](experiments/unrestricted-erasure-polish-2026-12-03.manifest.json) document reconstruction, which may vary with hardware and time limits.
- **Four copies.** The [profile witness](proofs/four_copy_profile_effects.md) passes a weaker model. Both integrated Gram witnesses fail 44 paired-swap equations and 76 harmonic equalities in the [common law](results/four-copy-common-law-2026-12-01.md). Solver timeouts left that run inconclusive. [Fractional trace cuts](proofs/cross-sign-fractional-trace-cuts.md) explain why a completion passing mixture tests can still fail.
- **Direct approaches.** The [large amplitude solve](results/unrestricted-amplitudes-high-memory-2026-11-30.md) exhausted memory. The [amplitude hierarchy](research/ame-moment-hierarchy.md) tracks which levels have certificates. The [historical queue](research_queue.json) and [logs](results/) retain obsolete priorities and incomplete attempts. Use the linked evidence to interpret them.

After the free extension question, the next distinct directions are to test joint compatibility of the stronger spectral bounds, then to examine the fixed-reference purity objective globally. No search in these directions was performed for this release. Keep exact certificates, numerical evidence and physical implications separate. Cite [the release](CITATION.cff) and the individual technical notes.
