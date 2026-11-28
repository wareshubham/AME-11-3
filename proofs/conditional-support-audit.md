# AME(11,3) conditional support obstructions

The unrestricted existence question remains open. This note proves additional
necessary conditions on the one-site conditional Schmidt space of a hypothetical
AME(11,3) state. It also sharpens the necessary conditions for equality in the
761-term product-basis bound. The arguments are exact and await independent
review.

## Latest work checked

The review used the GitHub tree at `53d8a77541c9bc0ee262d68aa428c66af920c582`,
which is the head of PR #1. Files retrieved from GitHub and the local `main`
snapshot reproduced its tree hash `7c7f73ffc1b44e7bf55effb555720899e838a209`.
The evaluator was held fixed. The following commands exited successfully.

| Command | Result |
| --- | --- |
| `python -B research/grouped_branches.py` | Reproduced the rational witness for all 891 complementary contraction identities. |
| `python -B research/product_overlap.py` | Reproduced the atom bound of `1/729` and its five equality distances. |
| `python -B research/golay_even_phase.py` | Reproduced the even-phase nullity of 23. |
| `python -B research/golay_quartic.py` | Reproduced the rank-10 image with zero full-support vectors. |
| `python -B research/golay_continuous.py` | Reproduced rank 704 over both the rationals and `F₃`. |
| `python -B -m unittest discover -s evaluator/tests` | All eight tests passed. |
| `python -B research/check_rank_eight.py` | Reproduced the eleven augmented ranks `46,43,43,43,46,40,37,35,25,46,55`. |

The grouped witness satisfies the stated moment relaxation. The additional
constraint below uses the action of individual physical Paulis on the same
conditional Schmidt space, which the grouped witness leaves undetermined.
[PR #1](https://github.com/wareshubham/AME-11-3/pull/1) ·
[Grouped-branches derivation](https://github.com/wareshubham/AME-11-3/blob/53d8a77541c9bc0ee262d68aa428c66af920c582/proofs/grouped-branches.md)

## Conditional Schmidt space in a stabilizer basis

Fix one site and let `Π` be the rank-three orthogonal projector onto its
opposite ten-site Schmidt space. The marginal on those ten sites is `Π/3`.
Choose any joint eigenbasis `|x⟩` of ten independent commuting Paulis,
with labels `x` in `F₃¹⁰`.
Write `L` for its maximal commuting Pauli label space and
`qₓ = ⟨x|Π|x⟩`. Then `qₓ ≥ 0` and `Σₓ qₓ = 3`. The claim is

```
qₓ + qᵧ ≤ 1 for all distinct labels x and y.
```

Consequently at least six basis rays are needed to contain the Schmidt
space. At least seven are needed if every nonidentity element of `L` has
weight at least six. At least nine are needed if `L` contains an element of
weight at most four, or if a single five-site subset supports two independent
elements of `L`.

**Low-weight shifts.** A Pauli `E` shifts the stabilizer labels by its
syndrome `d`, a character of `L`, up to phases on the basis vectors. If
`E` is nonidentity and has weight at most four, the AME marginal on the
flag together with its support gives `ΠEΠ = 0`. Thus `Π` and `EΠE†`
have orthogonal ranges, and the diagonal of their sum at any label `x`
is `qₓ + qₓ₋d ≤ 1`.

**Low-weight diagonal Paulis.** If `P ∈ L` is nonidentity and has weight
at most five, any one of its three eigenspace projectors `Q` has
`Tr(ΠQ) = 1` by the five-site marginal. Hence two labels in the same
eigenspace have combined diagonal weight at most one. If `P` has weight
at most four, `ΠQΠ = Π/3` follows by expanding `Q` in powers of `P`.
Then `QΠQ` has operator norm `1/3` because its nonzero eigenvalues equal
those of `ΠQΠ`. Every basis label lies in one of the three eigenspaces,
so `qₓ ≤ 1/3` for every `x`. This yields the nine-ray bound in this case.
If a single five-site subset supports two independent elements of `L`,
their nine joint eigenspace projectors each have expectation `1/9` in
`Π/3`. Each outcome requires at least one basis label in the support.

**Missing shifts.** Suppose `L` has minimum nonzero weight at least five.
If a nonzero syndrome `d` has no representative of weight at most four,
neither does `−d`. There must then be a weight-five member `P` of `L`
with `d(P) = 0`. To see this, choose a stabilizer ray `G` in the basis and
a Pauli `T` with syndrome `d` and `T³ = I`. The eleven-site vector
`Σⱼ |j⟩ TʲG / √3` is a stabilizer state with generators of the form
`X ⊗ T` and `Zᵏ ⊗ P`, with the phase of `P` chosen to fix `G` and `k`
set by commutation. In particular `k = 0` exactly when `d(P) = 0`.
Elements with a nonzero `X` exponent
have ten-site syndrome `±d`, so they have weight at least six counting
the flag. All other nonidentity elements also have weight at least six
unless a weight-five `P` has `d(P) = 0`. A stabilizer with minimum weight
at least six at length eleven contradicts Danielsen's classification of
Hermitian trace-self-dual additive codes. This is the
syndrome argument of the earlier conditional stabilizer exclusion, applied
to the basis independently of the hypothetical Schmidt space.
[Conditional stabilizer exclusion](https://github.com/wareshubham/AME-11-3/blob/53d8a77541c9bc0ee262d68aa428c66af920c582/proofs/conditional-stabilizer.md) ·
[Danielsen, Section VI](https://arxiv.org/abs/1106.2428)

For any two distinct labels, the difference either has a low-weight shift
representative, or the labels agree on a weight-five `P`. These give the
claimed pair inequality when `L` has minimum weight at least five. The
bound `qₓ ≤ 1/3` covers the other case.

**Equality at six labels.** The sum of the pair inequalities over the
support `A` gives `|A| ≥ 6`. If `|A| = 6`, all six diagonal weights
equal `1/2`, since every pair inequality must be an equality. In this
case every weight-five direction in `L` partitions the six labels into
three pairs, since `Tr(ΠQ) = 1` for each eigenspace projector `Q`.

Suppose further that `L` has minimum weight at least six. Every nonzero
shift is then represented by a Pauli of weight at most four, by the
missing-shift argument. For such an `E` of syndrome `d`, let
`R = Π + EΠE†`. This is an orthogonal projector. At every label in
`A ∩ (A+d)`, its diagonal is one, so it fixes that basis vector and its
off-diagonal entries in that row and column vanish. For two labels
`x,y ∈ A`, if precisely one belongs to `A+d`, this gives `Πₓᵧ = 0`,
since `EΠE†` has zero entries in the row or column outside `A+d`.

If `Πₓᵧ ≠ 0`, membership of `x` and `y` in `A+d` must therefore agree
for every shift `d`, including zero. Equivalently `x−A = y−A`, so
`y−x` belongs to the translation subgroup `H = {h : A+h = A}`.
Consequently `Π` is block diagonal on the cosets of `H` in `A`. The
subgroup has size either one or three because its size is a power of
three and divides six. Each block is a projector with trace `|H|/2`,
which is impossible by integrality of projector rank. This excludes
six labels for a basis of minimum weight at least six.

## Product-basis equality at 761 terms

Let `p` be a five-wise uniform probability distribution of support size
`N` on eleven ternary coordinates. The product-overlap result gives
`p(x) ≤ 1/729`. Put `q(x) = 729 p(x)` and define `δ(x) = 1 − q(x)` on
the support and zero elsewhere. The total deficit is `N−729`. Each
marginal of `δ` on at most five sites is integral, because the marginal
of `q` on a specified `j`-site outcome is `3^(6−j)` and the associated
support count is integral. [Product-overlap bound](https://github.com/wareshubham/AME-11-3/blob/53d8a77541c9bc0ee262d68aa428c66af920c582/proofs/product-overlap.md)

If some weight is strictly between zero and one, choose any
inclusion-minimal site set `S` with a nonintegral `δ` marginal. Write
`s = |S| ≥ 6` and let `H` be the outcomes on `S` with nonintegral
marginal. Every coordinate line through a point of `H` contains at
least two points of `H`, since its sum is integral by minimality.
Successively projecting onto any ordered `s−1` coordinates therefore
gives at least `2^(s−1)` outcomes. Each corresponds to a disjoint line
with a positive, integral deficit. This proves

```
N − 729 ≥ 2^(s−1).
```

For `N = 761`, every such minimal set has size exactly six. Moreover
each of its sites uses precisely two symbols on `H`. Three values on
one site would give at least `3·2⁴ > 32` projected outcomes upon starting
the projection there and omitting another site. The line condition now
forces `H` to be the entire binary box. In any coordinate direction
there are 32 lines through `H`, with one unit of deficit on each, and
the total deficit is already 32. Hence every outcome outside that binary
box has zero deficit, and the two deficits on any box edge sum to one.
The deficits consequently alternate between `a` and `1−a` for some
`0 < a < 1`. In particular every strictly intermediate product-basis
weight uses only the two specified symbols at each of those six sites.
The possibility of 761 terms requires further analysis.
[Earlier 761-term counting argument](https://github.com/wareshubham/AME-11-3/blob/53d8a77541c9bc0ee262d68aa428c66af920c582/proofs/fractional-support-gap.md)
