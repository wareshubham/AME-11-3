# Exact feasibility of swap-conditioned four-copy equations

The [one-pair conditioned equations](four_copy_projection_caps.md), the full sign-count equations, and all representation-conditioned projection bounds have a joint rational solution. The [certificate](../certificates/four_copy_conditioned_moments.json.gz) has 4,262 positive count weights in the full model. It satisfies all 4,603 equations and every projection bound. The verifier checks exchange symmetry of the two copy pairs, so this witness also satisfies the conditioned equations with the second pair in place of the first.

Without projection bounds the equations split by the total swap weight of pair \(12\). The same artifact contains independent exact solutions for all six blocks.

| Negative signs in pair \(12\) | Equation rows | Allowed counts | Positive witness weights |
| ---: | ---: | ---: | ---: |
| 0 | 132 | 655 | 126 |
| 2 | 771 | 3,509 | 546 |
| 4 | 1,251 | 5,702 | 771 |
| 6 | 1,308 | 5,232 | 792 |
| 8 | 899 | 2,851 | 596 |
| 10 | 242 | 702 | 196 |

Exact replay uses only Python's standard library. The numerical solves supplied proposed supports and active bounds. Rational elimination recovered the weights used in the verification.

```sh
python -S experiments/four_copy_conditioned_moments.py \
  certificates/four_copy_conditioned_moments.json.gz --verify
```

## Pair overlaps after conditioning on both sign patterns

For a fixed full sign pattern \(\epsilon\), jointly measure the local swap signs of pair \(12\) and condition on that pattern. The resulting normalized state \(\Psi_\epsilon\) is pure and lives in a tensor product whose local dimensions are \(r_+=6,r_-=3\). The same construction on pair \(34\) gives \(\Psi_\eta\). Conditional on both patterns, the two pair states are still independent, since the four copies are independent before either sign measurement.

If \(A\) is a subset where the two patterns agree, their conditioned reduced states \(\sigma_{\epsilon,A},\sigma_{\eta,A}\) live in the same Hilbert space. Exchange the two pairs on \(A\) by applying the permutation \((13)(24)\) on each site of \(A\). The expectation is
\[
\operatorname{Tr}(\sigma_{\epsilon,A}\sigma_{\eta,A})\ge0.
\]
At a \(++\) site this exchange has eigenvalue \(-1\) on \([31]\) and \(+1\) on \([4],[22]\). At a \(--\) site it has eigenvalue \(-1\) on \([211]\) and \(+1\) on \([22]\). The representations \([4]\) and \([22]\) are trivial on the double transposition. The antisymmetric parts of the two tensor products have dimensions \(\binom{6}{2}=15\) and \(\binom{3}{2}=3\), which account for the remaining sectors.

Fix the full sign counts \(m\). Let \(a_+\) and \(a_-\) be the number of selected \(++\) and \(--\) sites in \(A\). The signed subset count on \(d\) matching sites with \(z\) negative exchange eigenvalues is
\[
K_a(z;d)=\sum_j(-1)^j\binom zj\binom{d-z}{a-j}.
\]
Define \(O_{m,a}\) to be the average conditional pair overlap over full sign patterns of counts \(m\) and subsets of that selection size. Let \(P_m\) be the known full sign-count probability. The count weights determine \(O_{m,a}\) through
\[
\binom{m_{++}}{a_+}\binom{m_{--}}{a_-}P_m O_{m,a}
=\sum_{n\mapsto m}p_n
  K_{a_+}(n_{[31],++};m_{++})
  K_{a_-}(n_{[211],--};m_{--}).
\]
Each summand on the right counts all compatible selected subsets with their exchange signs. The denominator counts the subsets for one sign-pattern pair and includes the probability of the full sign-count group. Since all full sign patterns of the same weight have equal probabilities, the resulting average weights the compatible sign patterns uniformly.

All \(O_{m,a}\) are nonnegative. If \(m_{+-}=m_{-+}=0\), the two sign patterns are identical and \(O_{m,a}\) averages the purity of a reduced pure conditioned state. It is at least \(1/\min(d_A,d_{A^c})\), where \(d_A=6^{a_+}3^{a_-}\) and \(d_{A^c}=6^{m_{++}-a_+}3^{m_{--}-a_-}\). This follows from the Schmidt rank bound and Cauchy--Schwarz on the nonzero eigenvalues.

Let \(D_{b,a}=O_{(11-b,0,0,b),a}\). For every full sign-count group \(m\),
\[
2O_{m,a}\le D_{m_{-+}+m_{--},a}+D_{m_{+-}+m_{--},a}.
\]
Pointwise this follows from nonnegativity of the squared Hilbert--Schmidt distance between the two conditional reductions. For the averaging, fix the first pattern and a compatible selected subset. The number of second patterns at the prescribed overlap and counts is constant, independent of the chosen first pattern and subset. Thus the mean self-overlap of that first reduction is precisely the diagonal mean at its own total negative weight. The same argument applies to the second pattern.

The exact capped certificate violates 289 of the 1,120 lower bounds and 281 of the Hilbert--Schmidt distance inequalities. The verifier makes these comparisons with rational numbers. The floating-point examples in its diagnostic output are only for readability.

## A positive semidefinite condition

Fix a retained set \(A\) and one sign pattern on \(A\). The overlaps among all conditional reductions whose full sign patterns extend that pattern form a positive semidefinite Gram matrix. Averaging this matrix over site relabelings preserves positive semidefiniteness. Each entry of the averaged matrix is an \(O_{m,a}\) of the form above, with \(m\) set by the two full sign patterns and \(a\) set by their common pattern on \(A\). This imposes matrix constraints on the same count weights and retains information beyond the distance inequalities.

[Lean](../formalization/Ame11_3/FourCopyPairOverlaps.lean) checks the finite real inner-product inequalities behind the distance and Gram constraints. The connection to conditional quantum states and the count formula are given here. A [follow-up certificate](four_copy_overlap_grams.md) satisfies all overlap inequalities but fails some full Gram blocks. Unrestricted AME(11,3) remains open.
