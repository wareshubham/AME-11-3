# Four-copy sector counts with independent copy pairs

This is a necessary test for arbitrary pure-state AME(11,3). Form four independent copies of a candidate and label the copies \(1,2,3,4\). At each site, jointly measure the local \(S_4\) representation type and the signs of the commuting swaps \((12)\) and \((34)\).

## Local sectors and global support

The group of permutations of the four copies acts on the four copies of the local three-dimensional qutrit space. The multiplicity of an irreducible character \(\chi\) equals \(24^{-1}\sum_{\pi\in S_4} 3^{c(\pi)}\chi(\pi)\), where \(c(\pi)\) counts cycles. The trivial, standard, two-dimensional, and sign-twisted standard representations have multiplicities \(15,15,6,3\) respectively. The sign representation is absent, since the fourth antisymmetric power of a qutrit space is zero. The two-dimensional character is the standard character of the action on the three pairings of four copies.

In the table, a nonzero entry is the rank of the local simultaneous projector. Each nonempty joint sign eigenspace is one-dimensional on the irreducible representation space and carries the whole indicated multiplicity.

| Representation | \(++\) | \(+-\) | \(-+\) | \(--\) |
| --- | ---: | ---: | ---: | ---: |
| \([4]\) | 15 | 0 | 0 | 0 |
| \([31]\) | 15 | 15 | 15 | 0 |
| \([22]\) | 6 | 0 | 0 | 6 |
| \([211]\) | 0 | 3 | 3 | 3 |

Write \(Q_i\) for the corresponding rank-one projector on the representation space, omitting its multiplicity. For a representation \(\lambda\) and signs \((\epsilon,\eta)\), its permutation traces follow from the joint sign projector:
\[
r_i(\pi)=\operatorname{Tr}(Q_i\pi)
=\tfrac14\bigl(\chi_\lambda(\pi)
+\epsilon\chi_\lambda((12)\pi)+\eta\chi_\lambda((34)\pi)
+\epsilon\eta\chi_\lambda((12)(34)\pi)\bigr).
\]
The product of four identical pure states is fixed by global \(S_4\). Therefore a sector word with counts \(n=(n_i)\) has positive probability only when
\[
q(n)=\operatorname{Tr}\!\left(P_{\mathrm{inv}}\bigotimes_{\mathrm{sites}}Q_i\right)
=\tfrac1{24}\sum_{\pi\in S_4}\prod_i r_i(\pi)^{n_i}>0.
\]
If that trace vanishes, the invariant projector and the word projector have orthogonal ranges. For example, ten \([4]\) sites and one \([31]\) site give zero even when both swap parities are even.

## Exact marginals

Symmetrize the candidate's word distribution over sites and let \(p_n\) denote the resulting count probabilities. On five sites the candidate's marginal is \(I/243\), and its fourth tensor power is the normalized identity there. If \(k\) is any five-site count vector, the hypergeometric equations are
\[
\sum_{n\ge k}p_n\prod_i\binom{n_i}{k_i}
=\binom{11}{5}\binom{5}{k}\prod_i(d_i/81)^{k_i},
\]
where \(d_i\) is the local projector rank in the table.

In two copies the expected sign product on a site subset \(U\) is \(3^{-\min(|U|,11-|U|)}\), since a swap measures marginal purity. Fourier inversion on the binary sign patterns gives the probability \(s_b\) of each particular pattern with \(b\) negative signs:
\[
s_b=2^{-11}\sum_{a=0}^{11}3^{-\min(a,11-a)}
\sum_j(-1)^j\binom{b}{j}\binom{11-b}{a-j}.
\]
The exact values in units of \(1/(2^{11}3^5)\) are
\[
(11112,0,2904,0,712,0,184,0,40,0,24,0).
\]
The [Lean module](../formalization/Ame11_3/FourCopyPairMoments.lean) checks the finite Fourier calculation, including normalization and parity. The swap identity and representation derivation are given above.

The two complete sign patterns from copy pairs \(12\) and \(34\) are independent. If the combined sign counts are \(m=(m_{++},m_{+-},m_{-+},m_{--})\), the total probability over all sector counts \(n\) mapping to \(m\) must therefore equal
\[
\binom{11}{m}s_{m_{-+}+m_{--}}s_{m_{+-}+m_{--}}.
\]
This imposes exact constraints on full eleven-site measurements. The [verifier](../experiments/four_copy_pair_moments.py) constructs these equations and the invariant support test using integers and rational numbers.

## A further constraint from the invariant projection

For a fixed word in the local representation labels, each joint sign choice projects to a rank-one vector on the representation spaces, tensored with the identity on the multiplicity spaces. Compressing that sign projector to the globally invariant subspace gives an operator of norm \(q(n)\). Therefore its probability is at most \(q(n)\) times the probability of the underlying representation word.

After site symmetrization, let \(a\) be the four representation counts associated with \(n\). With \(M(n)=11!/\prod_i n_i!\) and \(M(a)=11!/\prod_\lambda a_\lambda!\), the strengthened inequality is
\[
p_n \le q(n)\frac{M(n)}{M(a)}
\sum_{n':\,a(n')=a}p_{n'}.
\]
It is a linear constraint with rational coefficients, retaining information discarded by the condition \(q(n)>0\).

## Exact result

The [rational certificate](../certificates/four_copy_pair_moments.json.gz) has 1,322 positive weights among the 18,651 allowed sector counts. It satisfies all 1,378 equations exactly, including 1,287 five-site equations and 91 full sign-count equations. Direct enumeration of local qutrit basis words agrees with the representation calculation on all 216 sector traces. The failed numerical attempts and the successful rescaled solve are recorded in [the experiment log](../results/experiments.jsonl).

The strengthened projection inequalities above exclude this certificate. It violates 36 of them. For example, the count \((0,1,0,0,0,8,2,0,0)\), in the order of the nonempty table entries, carries the entire weight of its representation profile \((0,1,8,2)\). Its projection bound permits at most one sixth of that weight.

The standalone verifier needs only Python's standard library. It checks the original equations exactly and recomputes the violations of the strengthened inequalities.

```sh
python -S experiments/four_copy_pair_moments.py \
  certificates/four_copy_pair_moments.json.gz --verify
```

The basic four-copy count constraints are feasible. A [follow-up certificate](four_copy_projection_caps.md) satisfies the projection inequalities as well. Unrestricted AME(11,3) remains open.
