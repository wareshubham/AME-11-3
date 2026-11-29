# Three-copy tests for AME(11,3)

The three-copy joint-projector relaxation is feasible. A restricted positive extension that only uses coherences between globally flipped charge words is infeasible. Both claims have rational certificates. An [extension with additional coherences](three_copy_coherences.md) establishes feasibility of the unrestricted positive extension relaxation. AME(11,3) existence remains open.

## Joint-projector probabilities

At each site, let \(C\) cycle the three copies and let \(F\) swap the first two. Decompose the local 27-dimensional space into the following four orthogonal subspaces:

- \(T\), the ten-dimensional symmetric cube
- \(A\), the one-dimensional antisymmetric cube
- \(+\) and \(-\), the eigenspaces of \(C\) for the two nontrivial cube roots

The \(+\) and \(-\) dimensions agree because \(F C F=C^{-1}\), and \(F\) exchanges these spaces. The trace of \(C\) is 3, by counting the computational basis words fixed by cycling three trits. Since its fixed space contains \(T\) and \(A\), both nontrivial eigenspaces have dimension 8, and the fixed space is exactly \(T\oplus A\).

If \(\psi\) is an AME state, \(\psi^{\otimes3}\) lies in the common fixed space of the global cycle and global swap. Measuring the local subspaces gives a word over \((T,A,+,-)\). Its counts \(n\) satisfy \(n_+-n_-\equiv0\pmod3\). When \(n_++n_-=0\), the global swap acts by \((-1)^{n_A}\), so \(n_A\) must be even. On any five sites the distribution is independent with single-site probabilities \(d/27\) for \(d=(10,1,8,8)\), since the three-copy marginal there is maximally mixed.

Averaging outcomes over permutations of the sites preserves the constraints. Let \(p_n\) be the probability of full counts \(n\). Conditional on \(n\), exchangeability gives the multivariate hypergeometric law on five-site counts \(k\). Thus the 56 equations, one for each four-component composition of 5, are
\[
\sum_n p_n\prod_j\binom{n_j}{k_j}
=
\binom{11}{5}\binom{5}{k_T,k_A,k_+,k_-}\prod_j (d_j/27)^{k_j}.
\]
The [joint-projector certificate](../certificates/three_copy_relaxation.json) gives nonnegative weights summing to one. The verifier checks each equation exactly. This shows that these necessary global symmetry and local measurement constraints alone cannot exclude AME(11,3).

## A restricted positive extension

Let \(P_w\) project onto the tensor product of the local subspaces specified by \(w\). Write \(\bar w\) for the word obtained by exchanging \(+\) and \(-\) everywhere, and let \(F_{\mathrm{all}}\) denote the global swap. For an allowed word with at least one charged site, project its block onto the global swap fixed space by applying the isometry \((I+F_{\mathrm{all}})/\sqrt2\) to \(\mathrm{ran}(P_w)\), and put the normalized identity on the image. The two summands have orthogonal ranges because \(w\ne\bar w\). For an allowed word with no charged site, use the normalized identity on \(\mathrm{ran}(P_w)\). All these operators are positive of trace one and supported on the globally permutation-symmetric space, as the global cycle and swap generate the three-copy permutation group.

Consider mixtures of these operators and average over site permutations. The resulting weights can also be chosen invariant under \(w\mapsto\bar w\), since the two image operators are identical. The diagonal of each five-site reduction gives exactly the count equations above. A coherence between \(w\) and \(\bar w\) survives the partial trace only when the complement contains no charged sites. In that case the complement swap contributes \((-1)^{n_A-k_A}\). For a fixed observed word with counts \(k\), exchangeability gives its probability by dividing the hypergeometric count formula by the number \(\binom{5}{k_T,k_A,k_+,k_-}\) of words with those counts. Thus requiring vanishing off-diagonal blocks adds the equations
\[
\sum_{n : (n_+,n_-)=(k_+,k_-)}
 (-1)^{n_A-k_A} p_n \prod_j\binom{n_j}{k_j}=0
\]
for \(k_++k_->0\) and \(k_+-k_-\equiv0\pmod3\). Each such block connects an observed charge word to its flipped word. The normalized local operator multiplying the signed sum is independent of the complement, so the signed sum must vanish.

For this model, the [separator](../certificates/three_copy_swap_orbit_separator.json) gives a rational vector \(y\) with \(A^{\mathsf T}y\ge0\) and \(b^{\mathsf T}y=-5771972923/47829690000<0\), where \(A p=b\) is the combined linear system. Therefore the model has no nonnegative solution. A general symmetric positive extension may have coherences between other charge words that can contribute to the same reduced off-diagonal blocks.

Symmetric extensions are studied as a hierarchy for pure-state marginal problems by Yu, Simnacher, Wyderka, Nguyen, and Gühne. The calculation here checks two particular models of the three-copy constraints. [A complete hierarchy for the pure state marginal problem in quantum mechanics](https://arxiv.org/abs/2008.02124)

## Verification

Run from the repository root. Only Python's standard library is needed to verify the saved rational data.

```sh
python experiments/three_copy_relaxation.py --verify certificates/three_copy_relaxation.json
python experiments/three_copy_relaxation.py --verify certificates/three_copy_swap_orbit_separator.json
```
