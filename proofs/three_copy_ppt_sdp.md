# Symmetry reduction for the full three-copy PPT test

This is a semidefinite test for a positive, globally symmetric three-copy extension that has identity marginals on every five sites and a positive partial transpose across one full copy. A pure AME state would supply such an extension. Feasibility of the test alone would still leave the pure-state question open.

## Signed pair-count variables

A candidate can be averaged over permutations of the sites and over local unitaries acting identically on the three copies. Both averages preserve positivity, the five-site identity marginals, global copy symmetry, and positivity after a full-copy partial transpose. The transpose changes the unitary on the transposed copy to its complex conjugate, so each term of the unitary average preserves the PPT condition.

By local Schur–Weyl decomposition the averaged operator is a direct sum over sites of symmetric, antisymmetric, and standard labels. It has a normalized identity on each local irreducible multiplicity factor of dimensions 10, 1, and 8, respectively. Its only non-scalar blocks are on the two standard charge labels. The global cycle selects charge-zero words. The global swap fixes each row and column, so flipping the charges in just the row or just the column multiplies the entry by \((-1)^a\), where \(a\) is the number of antisymmetric sites. Computational-basis conjugation exchanges the two charge labels simultaneously and conjugates their coefficients. Averaging with that conjugation is permitted and makes these coefficients real, since flipping both labels already preserves them.

For any six-entry ordered-pair count \(n\) in the original local basis, write the per-word entry as \(x_n/(4\binom{11}{n})\). The factor 4 matches the earlier coefficient convention and is a common positive scale. The global cycle makes disallowed pairs zero. The two flip relations and real symmetry identify entries up to signs. A pair count identified with its own negative is zero. This leaves 151 independent signed-orbit variables. The [exact marginal equations](three_copy_coherences.md) are the same 252 pair-count equations as before.

The local partial transpose converts the six original pair types into six [new pair types](three_copy_ppt_blocks.md). The full transform is the induced linear substitution on the homogeneous degree-eleven polynomial of pair counts. On the transposed side the global swap of copies 1 and 2 still fixes the support, as this swap acts on untransposed copies. Thus only even row and column parity are retained. Coefficients for a target with \(2k\) off-diagonal factors are real and carry the factor \((-3)^k\). For exact PSD tests the original and transposed entries can be multiplied by the common positive denominators \(4\cdot 11!\) and \(4\cdot120^{11}\cdot11!\), respectively. This makes the matrices integer linear in the signed variables.

## Small PSD blocks

Consider any fixed pattern with \(r\) two-dimensional factors. The operator on their two labels commutes with permutations of the \(r\) factors. The Schur–Weyl decomposition of a tensor power of a two-dimensional space has spin factors \(\operatorname{Sym}^{r-2j}(\mathbb C^2)\otimes\det^j\), for \(0\le j\le\lfloor r/2\rfloor\). A permutation-invariant operator acts identically on the repeated copies of each spin factor. One such copy is spanned by placing \(j\) singlets on ordered pairs of sites and using the symmetric Dicke vectors on the remaining \(m=r-2j\) positions.

For unnormalized Dicke vectors with \(k\) and \(l\) plus labels, the remaining sites have joint-label counts \((p,k-p,l-p,m-k-l+p)\) and multinomial multiplicity. Each singlet pair contributes one \((+,+)\) and one \((-,-)\) type for a positive term, or one \((+,-)\) and one \((-,+)\) type for a negative term. Summing over the choices of negative terms gives the binomial coefficients and signs in the verifier. The common positive factor \(2^j\) can be omitted.

On the original side the allowed Dicke vectors have \(2k-m\equiv0\pmod3\) and are combined with the \((m-k)\)-th vector with sign \((-1)^{a+j}\) to impose global swap symmetry. On the transposed side the vector is retained when \(a+j+m-k\) is even. The resulting 303 PSD blocks have size at most six. Positive diagonal congruences and exact common-kernel elimination are used only to improve the search conditioning. Exact verification constructs all of the original blocks.

The earlier explicit positive extension gives the expected check of these formulas. Its signed-orbit equations and exact marginals hold, all original spin blocks are PSD, and its transposed symmetric block at \((t,a,r,j)=(0,9,2,0)\) is precisely the negative quadratic form of the [previous minor](three_copy_ppt_blocks.md) on the sum of its two basis words, multiplied by the common positive scaling.

## Bounded numerical results

Clarabel returned `AlmostSolved` from the 93-dimensional marginal affine space, with scaled cone margin about −5.7e−9 after scaling by the Haar three-copy moment. The proposed-face retry inferred simple rational null vectors and reduced the affine dimension to 35. It still returned `AlmostSolved`, with scaled margin about −9.8e−9. Rounded candidates satisfied the affine equalities exactly but failed PSD in the verifier. The suggested kernel constraints are search restrictions until justified independently. Neither the numerical margins nor the failed recoveries certify infeasibility.

The initial attempt used less suitable scaling and also failed exact recovery. During the common-kernel retry a block-shape error was corrected and the search was rerun. The [experiment log](../results/experiments.jsonl) retains those outcomes. These attempts produced no full PPT certificate. The [factorized SDP](three_copy_factorized_sdp.md) later recovered an exact witness.

## Reproduction

Run from the repository root. The search uses NumPy, SciPy, SymPy, and Clarabel 0.11.1. The exact affine reduction can use python-flint 0.8.0 through SymPy.

```sh
python experiments/three_copy_ppt_sdp.py --find /tmp/three-copy-full-ppt.json
```

If the solver produces a rational candidate, the following command checks all marginals and exact PSD by rational elimination.

```sh
python experiments/three_copy_ppt_sdp.py --verify /tmp/three-copy-full-ppt.json
```
