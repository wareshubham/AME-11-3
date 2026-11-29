# A fractional-support gap for finite t-wise uniform distributions

**AME(11,3) research project · Technical note FS-01 · Version 1.0 · 29 November 2026**

Public repository manuscript; not peer reviewed. Individual authorship and affiliations have not been finalized. This note was prepared with AI-assisted mathematical drafting and formalization; human review and authorship confirmation are required before journal submission.

## Abstract

Let \(p\) be a \(t\)-wise uniform probability distribution on \(n\) coordinates with a common finite alphabet of size \(q\), and let \(m\) be a positive integer. If every atom has probability at most \(1/(mq^t)\), then its support size is either exactly \(mq^t\) or at least \(mq^t+2^t\). No rationality assumption on the probabilities is needed. The additive gap follows by studying a smallest marginal with a nonintegral scaled entry and counting its projections. A stronger, scaled finite-weight formulation has been machine checked in Lean 4.19.0 with mathlib. For five-wise uniform ternary distributions on eleven coordinates this yields the dichotomy \(729\) or at least \(761\), using a degree-five polynomial atom bound. The result is a necessary support restriction, not a resolution of AME(11,3).

**Keywords:** weighted orthogonal arrays, limited independence, support bounds, combinatorial trades, formal verification, absolutely maximally entangled states.

## 1. Main theorem

**Theorem 1 (fractional-support gap).** Let \(A\) be a finite nonempty alphabet with \(q=|A|\), let \(0\le t\le n\), and let \(m\ge1\) be an integer. Suppose \(p:A^n\to[0,1]\) is a probability distribution and for every set \(T\subseteq\{1,\ldots,n\}\) of size \(t\), and every \(y\in A^T\),

$$
\sum_{x:\,x|_T=y}p(x)=q^{-t}.
$$

If \(p(x)\le 1/(mq^t)\) for every \(x\), then, writing \(N=|\{x:p(x)>0\}|\),

$$
\boxed{N=mq^t\quad\text{or}\quad N\ge mq^t+2^t.}
$$

In the first case every positive probability is \(1/(mq^t)\).

The verified formulation works directly with real weights \(w:A^n\to[0,1]\): every \(t\)-coordinate fibre has mass \(m\), and every marginal entry on at most \(t\) coordinates is integral. It establishes the same dichotomy for the positive support. The probability formulation follows on putting \(w=mq^t p\), since for \(|S|\le t\) the scaled marginal entries are \(mq^{t-|S|}\), integers.

## 2. Proof

For a coordinate set \(S\) and a tuple \(y\in A^S\), write

$$
W_S(y)=\sum_{x:\,x|_S=y} w(x).
$$

If all \(w(x)\) are integers, each is zero or one. A fixed \(t\)-coordinate projection partitions the support into \(q^t\) fibres, each containing exactly \(m\) ones. Hence \(N=mq^t\).

Otherwise, the full-coordinate marginal contains a nonintegral entry. Choose a set \(S\) of minimum cardinality such that some \(W_S(y)\) is nonintegral. Necessarily \(|S|>t\). Define the nonempty set

$$
H=\{y\in A^S: W_S(y)\notin\mathbb Z\}.
$$

Fix \(y\in H\) and \(i\in S\). The sum of \(W_S\) over the coordinate line through \(y\), varying only coordinate \(i\), is \(W_{S\setminus\{i\}}(y|_{S\setminus\{i\}})\), an integer by minimality. If every other entry on the line were integral, the sum could not be integral. Thus there is a second member of \(H\) on this line.

Choose any \(t\)-element subset \(T\subset S\) and order its coordinates. Every realized prefix of length \(j<t\) in the projection of \(H\) extends to at least two distinct prefixes of length \(j+1\): take a point realizing that prefix and its partner on the next coordinate line. The two points agree on the prefix and differ at the next coordinate. Induction from the nonempty empty-prefix projection gives

$$
|\{y|_T:y\in H\}|\ge 2^t.
$$

Each projected tuple is the restriction of some nonintegral marginal entry, and therefore its original \(T\)-fibre contains an \(x\) with nonintegral \(w(x)\). Since \(0\le w(x)\le1\), this means \(0<w(x)<1\).

Every \(T\)-fibre has total weight \(m\), so it requires at least \(m\) positive entries. A fibre containing a strictly fractional positive entry needs at least \(m+1\) positive entries. There are at least \(2^t\) such fibres. Summing over the \(q^t\) disjoint fibres proves \(N\ge mq^t+2^t\).

Finally, if \(N=mq^t\), the fractional case is impossible, so each positive weight is one. Rescaling gives the equality statement. \(\square\)

## 3. Sharpness as a universal bound

The additive term cannot be increased uniformly over all parameters. Set \(q=2\), \(m=1\), \(n=t+1\), and let \(p\) be the uniform distribution on the full binary cube. All \(t\)-coordinate marginals are uniform, all atoms have probability \(2^{-(t+1)}\le2^{-t}\), and

$$
N=2^{t+1}=2^t+2^t.
$$

The theorem does not assert that the bound is sharp for every fixed choice of \(n,q,t,m\). In particular, attainability at 761 in the ternary instance below is not established.

## 4. Application to eleven ternary coordinates

Let \(p\) be five-wise uniform on \(\{0,1,2\}^{11}\). Fix any reference tuple \(a\), and let \(D\) be the Hamming distance of a random outcome from \(a\). The eleven mismatch indicators are five-wise independent with mean \(2/3\), so every polynomial of degree at most five in \(D\) has the same expectation as for a binomial random variable \(B\sim\operatorname{Bin}(11,2/3)\).

Take

$$
P(d)=\frac{(5-d)(6-d)(8-d)(9-d)(11-d)}{5\cdot6\cdot8\cdot9\cdot11}.
$$

On the integer domain \(0,\ldots,11\), each adjacent-root pair has nonnegative product, the last factor is nonnegative, and \(P(0)=1\). Consequently,

$$
p(a)\le \mathbb E[P(D)]
=\frac{\sum_{d=0}^{11}\binom{11}{d}2^d(5-d)(6-d)(8-d)(9-d)(11-d)}
{3^{11}\cdot5\cdot6\cdot8\cdot9\cdot11}
=\frac{5\,773\,680}{4\,209\,012\,720}
=\frac1{729}.
$$

This holds for every \(a\). Applying Theorem 1 with \(m=3,q=3,t=5\) gives

$$
N=729\quad\text{or}\quad N\ge729+32=761.
$$

For a hypothetical absolutely maximally entangled pure eleven-qutrit state, the squared coefficient magnitudes in any product orthonormal basis define such a five-wise uniform probability distribution. Thus the same dichotomy holds in every product basis. Excluding the equality case \(N=729\) requires additional quantum phase constraints; that exclusion is not established by this note or its Lean proof. The unrestricted existence question remains open.

The atom bound and its equality structure are recorded separately in [product-overlap.md](../proofs/product-overlap.md).

## 5. Formal verification and reproducibility

The main scaled-weight dichotomy and its ternary instance have been checked with Lean 4.19.0 and mathlib v4.19.0. The statements are named:

- `AME.fractional_support_gap`
- `AME.ternary_support_gap`

The [exact verified source](https://github.com/wareshubham/AME-11-3/blob/f2459d5c0acff8b554b4399e83e53856f60fcbdb/formal/AME/FractionalSupport.lean) is pinned to commit `f2459d5c0acff8b554b4399e83e53856f60fcbdb`. It was checked by [GitHub Actions run 46244984838](https://github.com/wareshubham/AME-11-3/actions/runs/46244984838) and merged in [pull request #2](https://github.com/wareshubham/AME-11-3/pull/2). The compiler reported only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` for both theorems; no `sorryAx` or custom axioms.

The Lean theorems use the integrality, uniform-fibre and unit-weight bounds as explicit hypotheses. This note's reduction from probability distributions, universal sharpness example, and derivation of the ternary point-mass bound are analytical arguments outside that particular Lean check. No claim is made that the entire quantum application has been formalized.

To reproduce the checked proof, install elan, check out the pinned commit, and run from the repository root:

~~~sh
cd formal
lake update
lake exe cache get
lake env lean AME/FractionalSupport.lean
~~~

Both axiom reports appear at the end of compilation.

## 6. Relation to prior work and scope of originality

Limited-independence atom bounds have a substantial literature; see Peled, Yadin and Yehudayoff [1] for the binary case. Minimum-volume combinatorial trades also exhibit the familiar \(2^t\) scale; see Ghorbani et al. [2] for the minimum volume of nonempty \([t]\)-trades and their relation to orthogonal arrays. Our elementary argument uses nonintegral real-weight marginals rather than the volume of a pair of integer trades. We do not claim originality for the binary branching principle itself.

The precise fractional-weight support dichotomy above is the subject of this technical note. A targeted literature search located these related results but is not sufficient to certify novelty or priority. Further literature review and independent mathematical review are invited.

## References

1. R. Peled, A. Yadin and A. Yehudayoff, “The maximal probability that k-wise independent bits are all 1,” *Random Structures & Algorithms* 38(4), 2011. [DOI: 10.1002/rsa.20329](https://doi.org/10.1002/rsa.20329), [arXiv:0801.0059](https://arxiv.org/abs/0801.0059).
2. E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. Krotov, “On the Volumes and Affine Types of Trades,” *The Electronic Journal of Combinatorics* 27(1), P1.29, 2020. [DOI: 10.37236/8367](https://doi.org/10.37236/8367), [arXiv:1810.02296](https://arxiv.org/abs/1810.02296).

**Suggested repository citation:** AME(11,3) research project, *A fractional-support gap for finite t-wise uniform distributions*, technical note FS-01, v1.0 (29 November 2026), public repository manuscript. Use the commit permalink for a fixed version. Individual author names and affiliations are to be confirmed before external submission.
