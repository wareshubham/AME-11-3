# Larger-site trivial-label moments from complementary purity

The [nine-label moment model](three_copy_fine_budget.md) fixes all count moments through degree five. Projecting six or more sites onto trivial labels gives further necessary inequalities. The complementary reduction of a pure state supplies the rank and eigenvalue bounds used below.

## Projection onto trivial labels

Let \(\rho=|\psi\rangle\langle\psi|\) be an AME(11,3) state, \(\Xi=\psi^{\otimes2}\) and \(Y=|\Xi\rangle\langle\Xi|\). Choose \(k\ge6\) sites \(S\), with complement \(T\) of size \(t=11-k\). Set \(d=3^t\). On the two copies of \(S\), fix a labeled swap pattern \(r\) with \(s\) symmetric and \(a\) antisymmetric sites. Write \(P_r\) for its projector and \(R=6^s3^a\) for its rank. The two rank-one trivial-label projectors are onto the normalized vectorizations of the one-site symmetric and antisymmetric projectors.

Define
\[
 M_r=\operatorname{Tr}_S[(P_r\otimes I)Y(P_r\otimes I)].
\]
Contraction of the vectorized \(Y\) with \(P_r/\sqrt R\) gives the vectorization of \(M_r/\sqrt R\). Indeed, the partial trace of \(P_rY\) equals that of \(P_rYP_r\) by cyclicity on the traced subsystem. The specified trivial-label probability, summed over all remaining labels, is \(\|M_r\|_F^2/R\).

For fixed \(S\), the matrices \(M_r\) are positive semidefinite and sum to \(Y_T=I/d^2\). In particular \(M_r\preceq \lambda I\) for \(\lambda=d^{-2}\). The projected vector \((P_r\otimes I)\Xi\) has Schmidt rank at most \(R\). Global copy-swap invariance places this vector's complementary factor in the swap-parity sector \((-1)^a\) on \(T\), of dimension \(D=d(d+(-1)^a)/2\). The labeled swap law \(p_j\) from [swap-refined realignment](three_copy_realignment.md) gives
\[
 q=\operatorname{Tr}M_r=\sum_{b=0}^t\binom tb p_{a+b}.
\]
For positive \(q\), Cauchy–Schwarz gives \(\|M_r\|_F^2\ge q^2/\min(R,D)\). For zero trace the matrix vanishes. Among nonnegative eigenvalues at most \(\lambda\) and with fixed sum \(q\), the largest sum of squares is
\[
 U(q,\lambda)=\lfloor q/\lambda\rfloor\lambda^2+
              (q-\lfloor q/\lambda\rfloor\lambda)^2.
\]
To maximize the sum of squares, transfer mass from the smaller of any two interior eigenvalues to the larger until one reaches an endpoint. Repetition leaves at most one interior eigenvalue. Dividing both bounds by \(R\) bounds the specified probability.

## Conditioning on the full swap shape

Further fix ket and bra swap words \(u,v\) on \(T\). The event has probability \(\|P_uM_rP_v\|_F^2/R\). If \(j(u)\) counts the antisymmetric sites in \(u\), the diagonal block \(P_uM_rP_u\) has trace \(q_u=p_{a+j(u)}\), rank at most \(m_u=\min(R,6^{t-j(u)}3^{j(u)})\) and eigenvalues bounded by \(\lambda\). Thus for \(u=v\),
\[
 q_u^2/m_u\le \|P_uM_rP_u\|_F^2\le U(q_u,\lambda).
\]
For distinct words, \(0\le\|P_uM_rP_v\|_F^2\le\min(q_uq_v,\lambda q_u,\lambda q_v)\). Positivity in orthonormal bases of the two ranges gives \(|(M_r)_{ij}|^2\le (M_r)_{ii}(M_r)_{jj}\), yielding the product upper bound. Also \(M_r^2\preceq\lambda M_r\) bounds the sum of squared entries of rows in \(u\) or columns in \(v\).

For a fine-label count vector \(c\) with mass \(w_c\), a row selects \(s\) trivial \(SS\) labels and \(a\) trivial \(AA\) labels. The observable is the sum of \(w_c\binom{c_0}{s}\binom{c_1}{a}\), over all counts for the unconditional row or over a single full swap shape \(B=(n_{SS},n_{AA},n_{SA},n_{AS})\) for the conditioned row. The counts of labeled events are respectively
\[
 \binom{11}{s,a,t},\qquad
 \binom{11}{B}\binom{n_{SS}}s\binom{n_{AA}}a.
\]
Every event in each row has the same derived bounds. For conditioned rows, the two diagonal traces are \(p_{n_{AA}+n_{AS}}\) and \(p_{n_{AA}+n_{SA}}\). The complement words agree exactly when \(n_{SA}=n_{AS}=0\). At order eleven the positive coincident-swap rows reduce to the previously fixed all-trivial weights.

## Verification procedure

The [experiment](../experiments/three_copy_high_trivial.py) reconstructs the archived rational law and checks the additional rows exactly. It also checks whether archived realignment demands alone exceed an upper bound. If the old law fails and the demands leave room for a replacement, the bounded interior-point solve searches for another nonnegative law for the same three-copy witness. A replacement certificate specifies support columns and a square set of equality rows. Selected active upper or lower bounds can serve as equality rows for the exact reconstruction. The verifier checks every original equality and every new inequality in rational arithmetic.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_high_trivial.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04l-fine-moments-ipm.output.json \
      --verify experiments/r04m-high-trivial.output.json

## Exact outcome

The earlier rational law violates eight of the 323 interval rows. Four failures are unconditional lower bounds, one is an unconditional upper bound and three are conditioned lower bounds. For example, with one trivial symmetric label and five trivial antisymmetric labels in the coincident full swap shape `(5,6,0,0)`, the earlier moment is `203665/609359740010496`. The required lower bound is `203665/228509902503936`.

The bounded re-fit supplies a rational basis of 1,336 count columns, using 14 higher-moment bounds as basis equations. The replacement law satisfies all 57 unconditional and 266 conditioned intervals, the 2,002 mixed moments through degree five, the 91 swap-shape totals, and the 860 realignment demands. An independent replay enumerates labeled subsets and expands the swap probabilities directly from the purities. The archived three-copy witness therefore survives the stronger relaxation. [Rational basis certificate](../experiments/r04m-high-trivial.output.json) · [Experiment and verification log](../results/experiments.jsonl)

The increased constraints are necessary for any pure AME(11,3) state. The experiment tests extensions of one archived three-copy witness.
