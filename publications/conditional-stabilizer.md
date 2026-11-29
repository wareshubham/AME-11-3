# A conditional stabilizer obstruction for absolutely maximally entangled qutrit states

**Shubham Ware · ChatGPT 6.2 (AI contributor)**

*AME(11,3) Research Project — Technical Note CS-02, v1.1 — 29 November 2026*

Public technical manuscript; general reduction analytical; eleven-qutrit corollary formalized with an explicit classification premise; independent peer review pending. [LaTeX manuscript](conditional-stabilizer.tex) · [PDF manuscript](conditional-stabilizer.pdf).

## Abstract

We prove a reduction for absolutely maximally entangled (AME) states on an odd number of qutrits. If the Schmidt space opposite one distinguished qutrit contains a stabilizer ray, then a stabilizer AME state exists with the same number of parties. The proof extracts a single stabilizer syndrome from a second conditional vector and replaces the remaining conditional vectors by Pauli translates of the stabilizer state. Danielsen's classification of self-dual additive codes over GF(9) therefore excludes every stabilizer ray from every one-site conditional Schmidt space of a hypothetical AME(11,3) state. We also obtain a covering consequence for five-uniform ten-qutrit stabilizer states. The result restricts arbitrary candidate states without assuming that their global states are stabilizer states; it does not settle AME(11,3).

**Keywords:** absolutely maximally entangled states, qutrits, Pauli operators, stabilizer codes, Schmidt spaces, quantum error correction.

## 1. Definitions and background

Let $r\ge1$ and $n=2r+1$. An AME($n,3$) state is a normalized vector in $(\mathbb C^3)^{\otimes n}$ whose reduction on any $r$ sites equals $I/3^r$. All smaller reductions are then maximally mixed. Write $\omega=e^{2\pi i/3}$ and use the single-qutrit operators $X|j\rangle=|j+1\rangle$ and $Z|j\rangle=\omega^j|j\rangle$, with indices in $\mathbb F_3$. A Pauli operator is a tensor product of powers of these operators, up to scalar phase. Its weight is the number of nonidentity local labels.

A pure stabilizer state on $2r$ sites is a joint eigenvector of a maximal commuting Pauli label space $L$, an isotropic subspace of dimension $2r$ over $\mathbb F_3$. Its common eigenbasis is indexed by the characters of $L$, with the reference state at label zero. Each Pauli $E$ translates the eigencharacter label by its syndrome $s(E)\in L^*$. Nondegeneracy of the symplectic commutation pairing gives every syndrome as the syndrome of some Pauli; $s(E)=0$ holds exactly for the labels in $L$. These standard stabilizer and codeword-stabilized constructions are discussed in [1,2].

## 2. Structural reduction

**Theorem 1 (conditional stabilizer reduction).** Let $r\ge1$. Suppose an AME($2r+1,3$) state has, across a one-site cut, a Schmidt space containing a stabilizer ray on the remaining $2r$ sites. Then a stabilizer AME($2r+1,3$) state exists.

**Proof.** Denote the distinguished site by $R$. Its reduced state is $I/3$, so the Schmidt decomposition can be chosen in the form

$$
|\psi\rangle=\frac{1}{\sqrt3}\bigl(|0\rangle G+|1\rangle U+|2\rangle V\bigr),
$$

where $G,U,V$ are orthonormal normalized vectors and $G$ is a stabilizer state. All normalized vectors in the opposite Schmidt space are accessible by choosing a suitable measurement basis on $R$.

The $r$-site marginal conditions containing $R$ imply that $G,U,V$ are each $(r-1)$-uniform and

$$
\langle U|E|G\rangle=\langle V|E|G\rangle=0
\qquad(\operatorname{wt}(E)\le r-1).
$$

Indeed, the off-diagonal blocks of a reduction containing $R$ and any $r-1$ remaining sites vanish, and the diagonal blocks are maximally mixed after the factor $1/3$ is removed. Taking smaller supports, including the identity, gives the displayed relations.

Expand $U$ in the common stabilizer eigenbasis of $G$. Choose a label $b$ with nonzero coefficient. Since $EG$ occupies exactly the basis ray labeled $s(E)$, no Pauli of weight at most $r-1$ has syndrome $b$. Taking inverses shows that none has syndrome $-b$ either. In particular $b\ne0$.

Next let $P$ be any nonidentity label in $L$ of weight at most $r$, phased so that $PG=G$. The projector onto its eigenvalue-one space is

$$
Q_P=\frac{I+P+P^2}{3}.
$$

The marginal on the $2r$ sites is $\rho=(|G\rangle\langle G|+|U\rangle\langle U|+|V\rangle\langle V|)/3$. Both $P$ and $P^2$ are traceless and supported on at most $r$ sites, hence $\operatorname{Tr}(\rho Q_P)=1/3$. The $G$ term alone contributes this entire value. Positivity forces $Q_P U=Q_P V=0$. Consequently the character exponent $b(P)$ is nonzero for every such $P$. The same single $b$ has all these properties, since it was chosen from the support of $U$.

Choose a Pauli $T$ of syndrome $b$, phased so that $T^3=I$. Define

$$
|\Phi\rangle=\frac1{\sqrt3}\sum_{j\in\mathbb F_3}|j\rangle T^jG.
$$

The three target rays have distinct labels $0,b,-b$. The state is stabilized by $2r-1$ independent generators of $\ker b\subseteq L$ (phased to fix $G$), together with $X_R\otimes T$ and $Z_R^{-1}\otimes P_0$, where $P_0\in L$ is phased to fix $G$ and chosen so that $b(P_0)=1$. They fix $\Phi$ and are independent: the last two have independent labels on $R$. Hence $\Phi$ is a pure stabilizer state.

It remains to show that $\Phi$ is AME. On a cut containing $R$ and $r-1$ other sites, each diagonal conditional marginal is maximally mixed because $G$ is $(r-1)$-uniform and $T$ is a product Pauli. Off-diagonal conditional blocks vanish: for each Pauli $E$ supported on those other sites, a matrix element between distinct labels $jb$ and $kb$ can be nonzero only if $s(E)=(k-j)b$, which has been excluded for both nonzero differences.

On a cut of $r$ sites not containing $R$, test any nonidentity Pauli $P$ supported there. If its label is outside $L$, its expectation is zero on each of the three basis rays. Otherwise, its three eigenvalues differ by the factors $1,\omega^{b(P)},\omega^{2b(P)}$, whose sum vanishes. The expectation of every nonidentity Pauli on the cut is thus zero. Pauli operators form a basis for the local matrix algebra, so the reduction is maximally mixed. This proves that $\Phi$ is AME and completes the reduction. $\square$

## 3. Eleven-qutrit obstruction

**Corollary 2.** In a hypothetical AME(11,3) state, the three-dimensional Schmidt space opposite any one site contains no stabilizer ray, including no product-local-unitary image of a stabilizer ray.

**Proof.** Set $r=5$ in Theorem 1. A stabilizer AME(11,3) would give a length-eleven trace-Hermitian self-dual additive code over GF(9) of size $3^{11}$ and minimum distance at least six. A nonidentity stabilizer of weight at most five would have a nonzero expectation in the state, contradicting maximal mixing. Danielsen's classification [3, Section VI] rules out minimum distance six, and the Singleton bound rules out larger distance. Therefore Theorem 1 excludes the hypothesized stabilizer ray. Product local unitaries preserve all AME marginal conditions, so applying their inverses proves the final assertion. $\square$

**Corollary 3 (Pauli covering).** For every five-uniform ten-qutrit stabilizer state $G$, the vectors $EG$, with $\operatorname{wt}(E)\le4$, span the entire ten-qutrit Hilbert space.

**Proof.** Otherwise there is a missing syndrome $b$. It is nonzero, and $-b$ is also missing by inversion. Five-uniformity forbids every nonidentity stabilizer label of weight at most five, so the condition on $b(P)$ in Theorem 1 is vacuous. The same three-ray construction is a stabilizer AME(11,3), contradicting [3]. $\square$

## 4. Discussion and limitations

The reduction is independent of any ansatz for the other conditional vectors and does not assume global Pauli symmetry. The codeword-stabilized framework [2] supplies standard syndrome machinery; the result isolates the implication from a single stabilizer ray in an otherwise arbitrary Schmidt space. The relationship between highly entangled subspaces and quantum error correction is developed in [4]. Novelty of this precise implication has not been established by an exhaustive literature review.

The general odd-qutrit reduction and covering argument are analytical. The eleven-qutrit Schmidt-space exclusion is now formalized in the Lean 4.33.1 package, with Danielsen's classification [3] retained as the explicit `DanielsenDistanceBound` premise. The declaration is `no_stabilizer_in_relabelled_conditionalSchmidt` in [ConditionalStabilizer.lean](../lean/AME113Results/ConditionalStabilizer.lean). This does not formalize the general odd-qutrit reduction or its product-local-unitary extension. [FR-03](formal-results-update.md) records the package's verification status and scope. Independent mathematical review remains pending. No nonexistence conclusion for arbitrary AME(11,3) states follows: a hypothetical state could have conditional Schmidt spaces containing no stabilizer rays. The original research argument is preserved in [proofs/conditional-stabilizer.md](../proofs/conditional-stabilizer.md).

## References

1. D. Gottesman, *Stabilizer Codes and Quantum Error Correction*, PhD thesis, Caltech (1997). [arXiv:quant-ph/9705052](https://arxiv.org/abs/quant-ph/9705052).
2. X. Chen, B. Zeng and I. L. Chuang, “Nonbinary codeword-stabilized quantum codes,” *Physical Review A* **78**, 062315 (2008). [DOI: 10.1103/PhysRevA.78.062315](https://doi.org/10.1103/PhysRevA.78.062315).
3. L. E. Danielsen, “On the classification of Hermitian self-dual additive codes over GF(9),” *IEEE Transactions on Information Theory* (2012), Section VI. [arXiv:1106.2428](https://arxiv.org/abs/1106.2428).
4. F. Huber and M. Grassl, “Quantum Codes of Maximal Distance and Highly Entangled Subspaces,” *Quantum* **4**, 284 (2020). [DOI: 10.22331/q-2020-06-18-284](https://doi.org/10.22331/q-2020-06-18-284).

**Contribution disclosure.** Shubham Ware is credited as the human project author; ChatGPT 6.2 is credited as an AI contributor to mathematical development, proof drafting and presentation. This public repository note is not a journal publication; no institutional affiliation is asserted. Human review, accountability and the target venue's AI disclosure rules must be addressed before external submission.

**Suggested citation:** S. Ware, *A conditional stabilizer obstruction for absolutely maximally entangled qutrit states*, AME(11,3) Research Project, Technical Note CS-02, v1.1 (2026), with ChatGPT 6.2 (AI contributor).
