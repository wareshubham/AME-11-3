# Linking two- and three-copy antisymmetric probabilities on large subsets

Let \(S\) be any \(k\)-site set of a hypothetical AME(11,3), with \(6\le k\le11\). Write \(p^{(2)}_S\) for the probability of an antisymmetric outcome on each site of \(S\) on two copies. Write \(p^{(3)}_S\) for the probability of a completely antisymmetric outcome on the same sites on three copies. Then
\[
 0\le p^{(3)}_S\le 3^{-11}p^{(2)}_S .
 \tag{1}
\]
This extends the three-copy event bound used in the [cubic tradeoff](cubic-antisymmetric-variance-tradeoff.md) to every large labeled subset.

Let \(\rho_S\) be the reduced state, and let \(B_S\) map two copies of its space to one dual copy, using the \(\varepsilon_{pqr}/\sqrt2\) contraction on every site. Then \(B_S^\dagger B_S\) is the tensor product of the two-copy antisymmetric projectors. Thus \(D_S=B_S\rho_S^{\otimes2}B_S^\dagger\succeq0\) has trace \(p^{(2)}_S\). The normalized three-copy antisymmetric vector on all the specified sites contracts the same two copies and then the third, with the extra factor \(3^{-k/2}\). Hence
\[
 p^{(3)}_S=3^{-k}\operatorname{Tr}(D_S\rho_S^{\mathsf T})
          \le 3^{-k}\|\rho_S\|_\infty\operatorname{Tr}(D_S).
\]
The transpose is in the basis used for the Levi-Civita symbol. The complement has at most five sites and its marginal is maximally mixed, so \(\|\rho_S\|_\infty=3^{-(11-k)}\) by purity. This proves (1). The identity also expresses \(p^{(3)}_S/(3^{-11}p^{(2)}_S)\), when the denominator is positive, as the fraction of the contracted positive operator \(D_S\) in the conjugate Schmidt support of \(\rho_S\).

## Registered replay

Audit (1) for \(k=6,\ldots,11\) on the archived [factorized PPT witness](../certificates/three_copy_factorized_ppt_extension.json). Use the inputs at commit 59c8112, one process, standard exact arithmetic for the sums, no random seed, a 30-second wall limit and a 1 GiB address-space budget. The three-copy modeled trace contributions are the signed diagonal orbit weights divided by four, by the convention in the [PPT model](three_copy_ppt_sdp.md). The labeled \(k\)-site probability is obtained by multiplying each diagonal weight by \(\binom ak/\binom{11}k\), where \(a\) is its number of antisymmetric sites. For the two-copy probability sum the [fixed full-word probabilities](two-copy-projectors.md) over extensions of the specified \(k\) antisymmetric sites. Record all six exact comparisons with (1), as well as whether the two-copy probability vanishes.

## Exact replay result

The archived point passes all six comparisons. The diagonal orbit weights sum to one. For \(k=6,7,8,9,10\), the exact ratios \(3^{11}p^{(3)}_S/p^{(2)}_S\) in increasing order of \(k\) are

| \(k\) | Ratio |
| ---: | ---: |
| 6 | \(28115431297200108/47194970918046875\) |
| 7 | \(16985008750536/122584340046875\) |
| 8 | \(41879757932064/858090380328125\) |
| 9 | \(522794056896/122584340046875\) |
| 10 | \(19535162688/24516868009375\) |

Both probabilities vanish for \(k=11\). The ten-site replay also gives \(p^{(3)}_S=1256119/5790786156342337500\), agreeing with the separate [ten-site audit](cubic-antisymmetric-variance-tradeoff.md#archived-three-copy-replay). All sums used exact fractions. These comparisons add necessary conditions to the joint moment model but leave this archived three-copy point feasible under the new rows.
