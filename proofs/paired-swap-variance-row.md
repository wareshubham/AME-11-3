# An exact paired-swap row from conditional purity variance

The [common-reference covariance identity](common-reference-purity-covariance.md) gives an exact linear equality on the site-averaged nine-outcome four-copy law. This couples the Haar postselection and outer partial-transpose observables without introducing additional variables.

Use the outcome order of the [paired-swap calculation](outer-fourth-paired-swaps.md), and write \(q_{\mathbf n}\) for the probability of outcome counts \(\mathbf n=(n_0,\ldots,n_8)\). Put \(R=r_{-+}+r_{+-}\), the total number of sites with unequal signs, and define
\[
 K(R)=\sum_j(-1)^j\binom Rj\binom{10-R}{5-j}.
\]
In this expression only words with an equal-sign singled-out site contribute, so \(R\le10\) on the terms used. Then every unrestricted AME(11,3) candidate must satisfy
\[
 \sum_{\mathbf n:\,R\le10} q_{\mathbf n}K(R)
   (5n_0+n_1-n_4+n_5-n_6)
   =\frac{7\cdot11\binom{10}{5}}{3\cdot243^2}.
 \tag{1}
\]

## Derivation

Fix a labeled \(1|5|5\) partition \(i,J,K\), and set \(m=243\). On the normalized conditional state for a Haar ray \(x\) on \(i\), let \(p_J(x)=\operatorname{Tr}[(\rho_J^x)^2]\). Let \(H(i,J)\) be the four-copy expectation of the symmetric projector \(P_{(4)}\) on \(i\), the product of the two paired swaps on every site of \(J\), and identity on the other sites. Haar averaging inserts \(P_{(4)}/15\) at \(i\). Each copy of the normalized conditional density matrix contributes a factor of three relative to the unnormalized conditional state because the reference is maximally mixed. Therefore
\[
 \mathbb E_x[p_J(x)^2]=\frac{81}{15}H(i,J).
\]
The conditional purity covariance gives \(\mathbb E_x[mp_J(x)]=3/2\) and \(\operatorname{Var}_x(mp_J(x))=(9/10)(v_J-1/6)\), where \(v_J=m^2 g(i,J)\) and \(g(i,J)\) is the unscaled outer fourth partial-transpose trace. Combining the first and second moments gives \(6H(i,J)-g(i,J)=7/(3m^2)\).

Average over all \(11\binom{10}{5}\) ordered choices of reference and first outer block. An outcome counted by \(n_0\) has reference irrep \((4)\) and signs \(++\). The signed sum over all possible \(J\) is \(K(R)\); each site in \(J\) with unequal signs contributes minus one. Thus \(H\) averages to the expectation of \(n_0K(R)/(11\binom{10}{5})\). The outer-fourth formula gives the average of \(g\) as the expectation of \((n_0-n_1+n_4-n_5+n_6)K(R)/(11\binom{10}{5})\). Their linear equality is exactly (1).

The equality allows an exact check of an archived rational count law. A violation excludes the law as an AME moment assignment, while satisfaction places no additional restriction on the feasibility of that particular law.

## Registered exact replay

Audit the archived [full overlap Gram witness](../certificates/four_copy_full_gram_sdp.json.gz) against (1). Use the certificate and its count-order implementation at commit `aa50fb86ef684531906f7fb74c9a7b4f03321b14`. The scope is the single rational identity, using one process, standard-library exact arithmetic, no random seed, a two-minute wall limit, and a 1 GiB address-space limit. Record equality or the sign of its residual. The following replay uses the original column ordering without invoking a solver.

```python
import gzip
import json
from fractions import Fraction
from math import comb

from four_copy_pair_moments import model

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

counts, _, _ = model()
with gzip.open("certificates/four_copy_full_gram_sdp.json.gz", "rt") as file:
    weights = json.load(file)["certificate"]["weights"]
value = Fraction()
for index, weight in weights:
    n, (_, minus_plus, plus_minus, _) = counts[int(index)]
    r = minus_plus + plus_minus
    if r <= 10:
        k = sum((-1)**j * choose(r, j) * choose(10-r, 5-j) for j in range(6))
        value += Fraction(weight) * k * (5*n[0] + n[1] - n[4] + n[5] - n[8])
target = Fraction(7 * 11 * comb(10, 5), 3 * 243**2)
residual = value - target
print((residual > 0) - (residual < 0))
```

Run the snippet with `PYTHONPATH=experiments`, from the pinned repository root. Store the sign and input checksums in the proof note after replay.

## Exact replay result

The published row (1) uses the proof's outcome order. In the raw certificate order used by the replay, the equal-sign line of the sign-twisted standard irrep is index 8. The original replay used index 6 in that position. In raw order the reference four-cycle diagonal is (1,-1,0,0,1,-1,0,0,1), as can be checked directly from the character traces in sectors(). The corrected left-hand side is approximately 0.12036117379560257, the target is approximately 0.10953614794492710, and their exact rational difference is positive. Its SHA-256 in Fraction string format is `e84e9dba449e91b6953f4e881f9e7acd9c058e0df020daa0cdf818082f046a7a`. Thus the archived law still fails the physical row. Its corrected scaled outer fourth moment is approximately 1.2588678243680058, above the upper bound of 1/3.

The original checksums for the certificate and count-order implementation were `920d6a4c073afd6df6528af9fa52b82bbeadeac1e891a02591100c44b4eae089` and `b5450f4117e7bf6e821311619313d90b4fc363cccdc3490f3ce0de9e2728af5e`. The full augmented Gram feasibility question remains open.
