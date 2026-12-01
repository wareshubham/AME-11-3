# Product-measurement prediction and quantum Hamming packing

For a hypothetical pure AME(11,3), fix a five-site block \(B\) and any
product basis on it. For an outside site \(j\), let \(P_j=243\rho_{Bj}\)
and let \(\Delta_B\) dephase \(B\) in the chosen basis. Define the loss
\[
 \ell_j=1-\operatorname{Tr}[(\Delta_B P_j)^2]/243
       =\|P_j-\Delta_B P_j\|_F^2/243.
\]
The projectors have rank 243 and \(\operatorname{Tr}_j P_j=I_B\).
Thus the diagonal blocks \(\eta_{j,b}\) are trace-one conditional states.
Writing \(\lambda_{j,b}\) for their largest eigenvalues, we have
\(\ell_j\ge 243^{-1}\sum_b(1-\lambda_{j,b})\) because
\(\operatorname{Tr}(\eta_{j,b}^2)\le\lambda_{j,b}\).

For **every pair** of outside sites \(j,k\), the common measurement basis satisfies
\[
 \ell_j+\ell_k\ \ge\ 11/810.
\]
At most one extension can be diagonal on \(B\), where the outside
qutrit may be left in an outcome-dependent state. This strengthens the
[three-diagonal-extension obstruction](two-copy-projectors.md#three-overlapping-diagonal-projectors-are-impossible).

## Packing the radius-one product subspaces

Condition on any outcome on two sites of \(B\). Work within that outcome,
on the remaining three sites \(C\) of \(B\) and the two extension sites
\(j,k\). All three-site marginals of this conditional state are maximally
mixed. Dephase \(C\), so the density is
\(\rho'=M^{-1}\sum_b|b\rangle\langle b|\otimes\eta_{jk,b}\), with \(M=27\).
Let \(v_b\) be the tensor product of \(b\) and top eigenvectors of the
two conditional one-site states. Let \(s_b\) be the probability that
both rank-one predictions succeed, and set
\(\epsilon=1-M^{-1}\sum_b s_b\). The tests commute, so the union bound
shows that the average of these conditional \(\epsilon\)'s over the first
two measured sites is at most \(\ell_j+\ell_k\).

The predicted mixture is \(\omega=M^{-1}\sum_b|v_b\rangle\langle v_b|\).
Fix any three-site set \(A\) and put \(r=|A\cap C|\). Both \(\omega_A\)
and \(\rho'_A=I/M\) are block diagonal on the measured \(r\) sites, with
each block of weight \(3^{-r}\). For a pure projector \(V\) and density
\(\eta\), the trace norm of their difference is at most
\(2\sqrt{1-\operatorname{Tr}(V\eta)}\). This follows from the rank-two
difference formula for pure states, a pure-state decomposition of \(\eta\),
and concavity of the square root. Applying these bounds before tracing
into each normalized block of \(A\) gives trace norm at most
\(2\sqrt{\epsilon_u}\) for block \(u\), where \(\epsilon_u\) is the mean
failure over its completions. A traceless Hermitian matrix of trace norm
\(2t\) has squared Hilbert–Schmidt norm at most \(2t^2\), by bounding
the sums of squared positive and negative eigenvalues separately.
Summing over the blocks with squared weights \(3^{-2r}\) gives
\[
 \sum_{b\ne c} |\langle v_{b,A},v_{c,A}\rangle|^2
   = M^2\|\omega_A-I/M\|_F^2 \le 2M^2\epsilon/3^r .
\]
For \(A=C\), the left side vanishes.

Let \(H_b\) be the projection onto the span of \(v_b\) and all single-site
replacements of its local factor by an orthogonal vector. Its rank is
\(1+5(3-1)=11\), since the six contributions are orthogonal. The ambient
dimension is \(3^5=9M\), so trace Cauchy–Schwarz gives
\[
 \sum_{b\ne c}\operatorname{Tr}(H_bH_c)
   \ge (11M)^2/(9M)-11M = (22/9)M .
\]

For \(b\ne c\), write \(x,y\) for the squared overlaps at \(j,k\). If the
inputs differ on all three sites, the trace overlap is zero, since two
replacements cannot remove three orthogonal factors. If they differ on
two, only the two opposite assignments of replacements to those sites
contribute. The trace is \(2xy\), twice the product overlap on the three
unaffected sites. If the inputs differ on just \(i\), replacing at \(i\)
on both sides contributes \(xy\), since the two single-site orthogonal
complements have intersection dimension one. Replacing at \(i\) on one
side and nowhere on the other contributes \(2xy\). Replacing at \(i\) on
one side and an extension site on the other contributes
\(2[(1-x)y+(1-y)x]\). A replacement on either common input gives zero
because the local factors there coincide. Thus the trace is
\(2x+2y-xy\le 2(x+y)\), twice the sum of the overlaps on the triples
formed by the two common inputs and either extension. These cases prove
\[
 \operatorname{Tr}(H_bH_c)\le
   2\sum_{\substack{|A|=3\\ A\ne C}}|\langle v_{b,A},v_{c,A}\rangle|^2.
\]
There are three triples with \(r=1\) and six with \(r=2\). The summed
upper bound is \(4M^2\epsilon(3/3+6/9)=20M^2\epsilon/3\).
Together with the lower bound this gives \(\epsilon\ge 11/(30M)=11/810\)
for each conditioned outcome. Averaging proves the stated loss bound.
The proof uses only flat five-site marginals on the original seven
sites. The prediction on each extension may depend on all five inputs.

## Aggregate losses for three or more extensions

Take \(t\) extensions and condition on any \(5-s\) sites of \(B\). The
state on the \(s+t\) retained sites has every \(s\)-site reduction
maximally mixed. Each possible successful joint prediction is a
rank-one product projector using the product-basis outcome on the
remaining \(s\) inputs and the top eigenvectors on the \(t\) extensions.
For any one such projector, extend its local vectors to product bases.
If \(L\) counts the misses, then
\(\mathbb E\binom{L}{r}=\binom{s+t}{r}(2/3)^r\) for \(r\le s\).
Any polynomial \(p\) of degree at most \(s\), with \(p(0)=1\) and
\(p(L)\ge0\) on the distance grid, bounds this projector's probability
by \(\mathbb E p(L)\). The bases for distinct predictions may differ.
The \(3^s\) success terms are still orthogonal on the retained inputs.
Summing the bounds and using the failure union bound gives
\(\sum_j\ell_j\ge 1-3^s\mathbb E p(L)\).

The polynomial \((L-3)(L-4)/12\) gives point cap \(2/27\) for \(t=3,s=2\).
The other polynomial rows below were verified over the rationals
by a forward-difference reconstruction of the binomial moments.

| Extensions | Retained inputs | Lower bound on total loss |
|---:|---:|---:|
| 2 | 3 | \(11/810\) from packing |
| 3 | 2 | \(1/3\) |
| 4 | 4 | \(16/35\) |
| 5 | 4 | \(43/70\) |
| 6 | 4 | \(2/3\) |

The average of the losses over the six extensions is at least \(1/9\)
for every product basis of \(B\). These inequalities constrain families
of marginals arising from common seven-site or larger densities.
An upper bound forced by unrestricted AME that contradicts these lower
bounds is open.

[Registered computation](../experiments/five-site-prediction.manifest.json)
· [Exact polynomial certificates](../experiments/five-site-prediction.output.json)

## A constraint on joint local Gram operators

There is a basis-independent form of the same obstruction in the
eight-dimensional real space of traceless Hermitian operators on each
input site \(i\). Use bases orthonormal for normalized trace and expand
\(P_j=(I+\sum_{a=1}^8Y_a\otimes A_a)/3\) across \(i\) and its complement
inside \(Bj\). The identity coefficient follows by tracing \(i\).
The Gram \(G_{j,i}\) with entries
\(\tau(A_a A_b)\) is positive and has trace two because \(P_j\) is a
projection with normalized trace \(1/3\).
A basis dephasing at \(i\) projects the \(Y_a\) onto the two-dimensional
traceless diagonal plane with projector \(\Pi_i\). Its single-site
loss, in the same normalization as \(\ell_j\), is
\((2-\operatorname{Tr}(\Pi_i G_{j,i}))/3\).

For commuting orthogonal projections \(\Delta_i\) on Hilbert–Schmidt
space, \(I-\prod_i\Delta_i\preceq\sum_i(I-\Delta_i)\). Thus the loss of
dephasing all five inputs is bounded above by the sum of the five
single-site losses. For any subset \(J\) of outside sites with
loss bound \(c_J\) from the table, every set of five diagonal planes satisfies
\[
 \sum_{i\in B}\operatorname{Tr}\!\left(\Pi_i
           \sum_{j\in J}G_{j,i}\right)
   \le 10|J|-3c_J .
\]
Equivalently each term on the left can be maximized independently over
the traceless diagonal planes of that site. For six extensions the
bound is 58, and for three it is 29. This couples the local Grams of
different six-site marginals through a single product measurement.

The radius-one calculation was [independently replayed](../experiments/five-site-prediction-packing-replay.log)
by enumerating tensor-factor traces at the 28 overlap corners.
That replay also checks a tight four-qutrit radius-one packing.

## A global bound in a fixed product basis

Fix one product basis on all eleven qutrits. At most 66 of the
462 six-site support projectors can have full normalized dephasing
loss strictly below \(11/1620\). In fact full dephasing loses at
least as much squared Hilbert–Schmidt norm as dephasing on a
five-site subblock. If two qualifying supports shared five sites,
their respective losses on the common block would sum to strictly
less than \(11/810\), a contradiction. For a fixed four-set, the
two extra sites of any qualifying six-set containing it are
therefore disjoint from the two extra sites in each other such
six-set. At most three disjoint pairs fit in the seven remaining
sites. Counting all incidences of qualifying six-sets and their
four-subsets gives an upper bound \(3\binom{11}{4}/\binom64=66\).
The statement includes exact diagonal projectors as a special case.

## At most 28 exactly diagonal supports in a fixed product basis

For exact diagonality the ternary parity argument gives one affine
parity on each qualifying six-set, since its diagonal support projects
bijectively onto every five of the six coordinates. Let \(L\) be
the span over \(\mathbb F_3\) of those parity labels in the fixed
basis. The full amplitude support lies in a single affine coset
of \(L^\perp\). Every nonzero label in \(L\) has weight at least six,
since a lower-weight parity would constrain a maximally mixed
marginal. If \(\dim L\ge5\), the coset has at most 729 points.
The amplitude bound requires at least 729, and the arbitrary
complex phase exclusion rules out equality.
[Parity reduction](three_copy_tripartition_saturation.md#six-site-diagonal-supports-give-product-constraints)
· [Support bound](support.md) · [Golay phase exclusion](golay_phases.md)

If \(\dim L\le3\), there are at most \((3^3-1)/2=13\) lines,
with one distinct line required per diagonal support. Otherwise
\(\dim L=4\), so there are 40 lines. If all eleven coordinates
are active, each coordinate is nonzero on 27 lines, since 54
vectors of a four-dimensional ternary space lie outside the
kernel of an active coordinate. Hence the sum of the 40 line
weights is 297. Their baseline weight six accounts for 240,
so at least \(\lceil57/5\rceil=12\) lines have weight above six.
At most 28 diagonal supports remain.

If at most nine coordinates are active, pad that active set to
nine. Within this nine-set, the complements of the qualifying
six-sets are triples, and no two can share a pair because the
six-sets would share five sites. Each triple uses three pairs,
so at most \(\binom92/3=12\) qualify. If ten coordinates are
active, the restricted \(L\) has parameters \([10,4,6]_3\).
Its distance is exactly six since the generating parities
have weight six. The unique code with those parameters is
obtained by shortening the \([11,5,6]_3\) dual Golay code on
one coordinate. Shortening lowers the dimension by one,
keeps distance at least six, and the average nonzero weight
is \(270/40<7\). Restoring the zero coordinate, equivalence
by coordinate permutations and nonzero coordinate scalars
embeds \(L\) into the dual Golay code. Those transformations
are product-basis relabelings. The affine coset of \(L^\perp\)
then lies in a union of three cosets of the ternary Golay
code, which is already excluded with arbitrary complex
coefficients. [Uniqueness after Lemma 3](https://pure.tue.nl/ws/files/1447906/462074.pdf#page=49)
· [Golay coset exclusion](golay-four-cosets.md)

The bound of 28 uses exact parity labels in one fixed product
basis. The separate bound of 66 applies at positive tolerance
and uses the conditional packing inequality alone.
