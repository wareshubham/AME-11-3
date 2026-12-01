# Product-measurement prediction and quantum Hamming packing

For a hypothetical pure AME(11,3), fix a five-site block (B) and any
product basis on that block. For an outside site (j), let
(P_j=243ho_{Bj}) be the rank-243 support projector and let
(Delta_B) dephase (B) in the chosen basis. Define the normalized loss
[
 ell_j=1-rac{operatorname{Tr}[(Delta_B P_j)^2]}{243}.
]
This is also (|P_j-Delta_B P_j|_F^2/243). The partial trace
(operatorname{Tr}_j P_j=I_B) makes each diagonal block (eta_{j,b})
a trace-one conditional qutrit state. If (lambda_{j,b}) is its largest
eigenvalue, then
[
 ell_j ge 243^{-1}sum_b (1-lambda_{j,b})
]
because (operatorname{Tr}eta_{j,b}^2lelambda_{j,b}).

For **every pair** of outside sites (j,k), the same measurement basis
satisfies
[
  ell_j+ell_k ge rac{5}{15309}.
]
In particular at most one extension can be diagonal on (B), even if
its qutrit is left in an outcome-dependent state. This strengthens the
earlier [three-diagonal-extension obstruction](two-copy-projectors.md#three-overlapping-diagonal-projectors-are-impossible).

## Packing the radius-one product subspaces

Set (M=243) and use the seven sites (B,j,k). Dephase (B) in the
actual seven-site reduced state to get (ho'=M^{-1}sum_b
|banglelangle b|otimeseta_{jk,b}). Every five-site reduction of
(ho') is still (I/M). Choose top eigenvectors of (eta_{j,b})
and (eta_{k,b}), and denote their product with (|bangle) by
(|v_bangle). Let (s_b) be the probability that the two corresponding
rank-one tests both succeed in (eta_{jk,b}).
Set (epsilon=1-M^{-1}sum_b s_b). The two tests commute, so their
failure union bound gives (epsilonleell_j+ell_k).

The predicted mixture is (omega=M^{-1}sum_b |v_banglelangle v_b|).
For a pure projector (V) and density operator (eta), the trace
distance in trace-norm units is at most (2sqrt{1-operatorname{Tr}Veta}).
This follows from the rank-two difference formula for pure states,
a decomposition of (eta) into pure states, and concavity of the square
root. Applying the same concavity to the blocks and contracting to any
five-set (A) gives (|omega_A-I/M|_1le 2sqrt{epsilon}).
A traceless Hermitian matrix with trace norm (2t) has squared
Hilbert–Schmidt norm at most (2t^2), by bounding the sums of squared
positive and negative eigenvalues separately. Consequently
[
 sum_{b
e c}|langle v_{b,A},v_{c,A}angle|^2
  = M^2|omega_A-I/M|_F^2 le 2M^2epsilon .
]

Let (H_b) be the projection onto the span of (v_b) and its single-site
replacements by vectors orthogonal to its local factor. It has rank
(1+7(3-1)=15), since those eight summands are mutually orthogonal.
The dimension is (3^7=9M), so trace Cauchy–Schwarz gives
[
 sum_{b
e c}operatorname{Tr}(H_bH_c)
 ge rac{(15M)^2}{9M}-15M = 10M.
]
To upper bound the same sum, let (T_{b,i}) be the projection with
identity at site (i) and rank-one factors of (v_b) elsewhere. Then
(H_blesum_i T_{b,i}). For distinct (i,h), (operatorname{Tr}(T_{b,i}T_{c,h}))
is the product of squared local overlaps on the five remaining sites.
For (i=h) it is three times the product on six sites. Bound this latter
product by the average of the six five-site products obtained by
omitting another site, since each squared local overlap is at most one.
Over all (i,h) each five-set then has total coefficient (2+2(3/6)=3).
Positivity of the trace pairing with positive matrices gives
[
 sum_{b
e c}operatorname{Tr}(H_bH_c)
 le 3inom75,2M^2epsilon.
]
Hence (epsilonge 10/(126M)=5/15309). The dimension argument requires
only the flat five-site marginals of the seven-site density and applies
without any common eigenbasis on the two extension qutrits.

## Stronger aggregate losses for three or more extensions

Take (t) extensions and condition on any (5-s) sites of (B). The
state on the (s+t) retained sites has every (s)-site reduction
maximally mixed. Each possible successful joint prediction is a
rank-one product projector, using the product-basis outcome on the
remaining (s) sites of (B) and the top eigenvectors on the (t)
extension sites. For any one such projector, extend its local vectors
to product bases and let (L) count the misses. Then
(mathbb Einom{L}{r}=inom{s+t}{r}(2/3)^r) for (rle s).
Any polynomial (p) of degree at most (s), with (p(0)=1) and
(p(L)ge0) on the distance grid, bounds this projector's probability
by (mathbb E p(L)). The bases for distinct predictions may differ.
The (3^s) success terms are still orthogonal on their retained sites
of (B), so summing the bounds and using the failure union bound gives
(sum_jell_jge 1-3^smathbb E p(L)).

The elementary polynomial ((L-3)(L-4)/12) gives point cap (2/27)
for (t=3,s=2). The other rows below were verified over the rationals
by a forward-difference reconstruction of the binomial moments.

| Extensions | Retained sites of (B) | Lower bound on total loss |
|---:|---:|---:|
| 2 | 5 | (5/15309) from packing |
| 3 | 2 | (1/3) |
| 4 | 4 | (16/35) |
| 5 | 4 | (43/70) |
| 6 | 4 | (2/3) |

In particular the average for the six extensions is at least (1/9)
for every product basis of (B). These inequalities constrain a single
common seven-site or larger density. They exclude low-loss families of
marginals. The proof does not give an upper bound on the loss from the
unrestricted AME equations that contradicts them.

[Registered computation](../experiments/five-site-prediction.manifest.json)
· [Exact polynomial certificates](../experiments/five-site-prediction.output.json)
