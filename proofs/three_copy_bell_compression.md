# Local Bell sectors and consecutive Fourier orders

The [Fourier Choi bounds](three_copy_fourier_choi.md) use the global maximally entangled eigenvector of each matrix \(C_J=F_J^\Gamma\). Here the individual sites of the complement also supply fixed Bell-projector traces. Compressing one such projector gives a second relation between Fourier energies at consecutive orders.

## Fixed local Bell traces

Fix a set \(S\) of size \(k\ge6\), its complement \(T\) of size \(t=11-k\), and \(J\subseteq S\) of size \(j\). On the pair of copies of site \(i\in T\), let \(P_i\) be the projector onto the normalized maximally entangled vector. For \(U\subseteq T\), write \(P_U=\prod_{i\in U}P_i\), acting as the identity elsewhere. Since \(P_i^\Gamma=V_i/3\),
\[
 \operatorname{Tr}(P_U C_J)=3^{-|U|}\operatorname{Tr}(V_U F_J)
 =3^{-|U|}p_{j+|U|},
 \qquad p_s=3^{-\min(s,11-s)}.
\]
Measure each \(P_i,I-P_i\). The trace of the block for one fixed mask of \(h\) Bell sites is
\[
 m_h(j)=\sum_{u=0}^{t-h}(-1)^u\binom{t-h}{u}3^{-h-u}p_{j+h+u}.
\]
Its dimension is \(8^{t-h}\), and there are \(\binom{t}{h}\) masks of the same size. The all-Bell mask is precisely the fixed global eigenvector.

Put \(A=C_J\) and \(B=C_{S\setminus J}\), with caps \(a,b\) and rank bounds \(R_A,R_B\). For each mask, the squared norm of its diagonal block of \(A\) is at least the squared block trace divided by the smaller of its dimension and the applicable rank bound. One subtracts one from the latter bound outside the all-Bell mask. Apply the same bound to \(B\), and to \((A\pm B)/2\), with off-mask rank bounds at most \(R_A+R_B-2\). Summing these lower bounds is valid because the retained blocks are orthogonal.

The overlap admits a complementary upper bound. If \(P\) denotes a mask projector with masses \(x,y\) for \(A,B\), Cauchy–Schwarz on the full block row gives
\[
 \big|\operatorname{Tr}(PAB)\big|
 \le \sqrt{\operatorname{Tr}(PA^2)\operatorname{Tr}(PB^2)}
 \le \sqrt{abxy}.
\]
For the all-Bell mask the exact contribution is \(ab\). The implementation rounds other square roots upward to dyadic rationals with 80 fractional bits via integer arithmetic. Intersecting these bounds with the prior Choi intervals gives six strictly improved stand-alone boundaries after summing over \(J\).

## One-site compression

Fix \(i\in T\). Let \(D=S\cup\{i\}\) and \(T'=T\setminus\{i\}\). Use superscript \(D\) to denote the Fourier matrices formed with the new cut. The compressed operator on both copies of \(T'\) satisfies
\[
 \langle\Omega_i|C_J|\Omega_i\rangle
 =\frac{1}{3}\big(F^D_{J\cup\{i\}}\big)^{\Gamma'}.
\]
This follows by tracing the doubled site \(i\) against \(P_i\) and moving its partial transpose to the projector, where it becomes \(V_i/3\). The swap can then be grouped with \(V_J\).

Write \(N_k\) for the total Fourier energy \(\sum_{J\subseteq S}\|F_J\|_F^2\) after averaging over sites. Complementary Fourier matrices have the same squared norm. Exactly half of the energy at the new cut is contributed by subsets containing \(i\), so
\[
 \sum_{J\subseteq S}\|P_i C_J P_i\|_F^2=N_{k+1}/18.
\]
To handle parity, let \(L=D\setminus\{i\}=S\). The cross term of compressed \(A\) and \(B\) uses the two larger-cut indices \(J\cup\{i\}\) and \(L\setminus J\cup\{i\}\), where the latter denotes \((L\setminus J)\cup\{i\}\). The two indices differ by symmetric difference with \(L\). Complementing both leaves their inner product unchanged. Therefore the sum of compressed cross terms is one eighteenth of the full Fourier autocorrelation at shift \(L\). By Parseval this autocorrelation is the sum of \(2^{k+1}(-1)^{|r|-\mathbf1_{i\in r}}\|M_r^D\|_F^2\). Averaging the distinguished site makes the weight on swap-word size \(u\) equal to
\[
 (-1)^u\big(1-2u/(k+1)\big).
\]
Call the resulting signed energy \(I_{k+1}^{\mathrm{marked}}\). The sums of squared norms of the compressed parity matrices \(P_i(A\pm B)P_i/2\) are exactly
\[
 \big(N_{k+1}\pm I_{k+1}^{\mathrm{marked}}\big)/36.
\]

## Bounding the energy outside the compression

For a Hermitian matrix \(M\) and \(P=P_i\), define the omitted energy as \(\|M\|_F^2-\|PMP\|_F^2\). Its lower bound comes from disjoint mask diagonal blocks in \(I-P\), where each retained block contributes at least its squared trace divided by its rank bound. This works for \(M=A\) and \(M=(A\pm B)/2\).

To bound the omitted energy of \(A\) above, let \(Y=(I-P)A(I-P)\), with trace \(q_Y\), and let \(X\) be the block of \(A\) in \(P\) after removing its fixed global Bell eigenvector, with trace \(q_X\). The removed vector has no off-diagonal couplings. If \(Z\) is the off-diagonal block, positivity and the cap give
\[
 \|Z\|_F^2\le q_Xq_Y,\qquad
 \|Y\|_F^2+\|Z\|_F^2\le a q_Y,\qquad
 \|X\|_F^2+\|Z\|_F^2\le a q_X.
\]
The first inequality follows from the entrywise Cauchy–Schwarz bound for a positive matrix. The other two follow from \(A^2\preceq aA\). The omitted energy is \(\|Y\|_F^2+2\|Z\|_F^2\). Use the lower bounds on \(\|X\|_F^2\) and \(\|Y\|_F^2\) and the capped-squares upper bound on \(\|Y\|_F^2\) to bound it. For a parity matrix, apply the triangle inequality to the omitted operator coordinates of \(A\) and \(B\), using the separate upper bounds and dividing the squared result by four.

Sum over \(J\subseteq S\). The resulting lower and upper bounds apply to the differences of the total, even and odd energies at order \(k\) and their respective compressed energies at order \(k+1\). There are 30 rows across \(k=6,7,8,9,10\). The marked weight is linear in the same unconditional count moments as the preceding Parseval test. All three differences can therefore be tested directly on a rational count law.

## Replay

The [experiment](../experiments/three_copy_bell_compression.py) tests the 30 consecutive-order bounds and six improved stand-alone bounds. Any numerical refit must recover an exact rational law satisfying the cumulative system.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_bell_compression.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04q-fourier-choi-basis.output.json \
      --verify experiments/r04r-bell-compression.output.json

## Exact result

The preceding rational law satisfies all 36 added inequalities and all earlier constraints. The experiment reuses its exact basis without running a numerical refit. The recorded interval table also retains the local boundaries that coincide with the earlier Choi bounds.

The independent replay counts every eligible labeled subset in the reconstructed law. It also directly verifies 184 Bell-mask traces, 92 one-site compressions and 19 marked Parseval identities on exact three-qutrit GHZ and four-qutrit AME controls. The strengthened relaxation remains feasible for the fixed archived three-copy witness. Unrestricted AME(11,3) remains open. [Exact audit and reused basis](../experiments/r04r-bell-compression.output.json) · [Experiment and verification log](../results/experiments.jsonl)
