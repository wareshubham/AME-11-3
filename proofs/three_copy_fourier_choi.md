# Choi spectral bounds for complementary Fourier energies

Let \(S\) be a set of \(k\ge6\) sites and let \(T\) be its complement, of single-copy dimension \(d=3^{11-k}\). Use the [swap-compression Fourier matrices](three_copy_swap_compression.md)
\[
 F_J=\operatorname{Tr}_S[V_J\rho^{\otimes2}],\qquad J\subseteq S.
\]
The trace removes both copies of \(S\). Here \(\rho\) is a hypothetical pure AME(11,3) state. Global copy-swap symmetry gives \(F_{S\setminus J}=V_TF_J\), and \(F_J\) commutes with \(V_T\).

## Positive matrices from partial transposition

Write the reduction to \(J\cup T\) in blocks \(R_{i\ell}\) on \(T\), using a basis on \(J\). Define \(L(E_{i\ell})=R_{i\ell}\), so the reduction is the Choi matrix of the completely positive map \(L\). The swap contraction and the partial transpose \(\Gamma\) on the second copy of \(T\) give
\[
 F_J=\sum_{i,\ell}R_{i\ell}\otimes R_{\ell i},\qquad
 C_J:=F_J^\Gamma=\sum_{i,\ell}R_{i\ell}\otimes\overline{R_{i\ell}}.
\]
The matrix \(C_J\) is the Choi matrix of \(L L^*\) with its tensor factors exchanged, where the adjoint is in the Hilbert–Schmidt inner product. Indeed, \(L L^*(E_{ab})=\sum_{i,\ell}R_{i\ell}\overline{(R_{i\ell})_{ab}}\). Thus \(C_J\) is positive semidefinite.

For any subsystem of size \(j\), write \(p_j=3^{-\min(j,11-j)}\) for its purity. Set \(j=|J|\) and \(m=\min(k-j,11-k+j)\). The reduction to \(J\cup T\) has rank \(3^m\), with each nonzero eigenvalue equal to \(p_{k-j}\), by Schmidt decomposition and maximal mixing on the smaller side. The Choi matrix of \(L^*\) is the conjugate of the Choi matrix of \(L\) with its factors exchanged. The Choi matrix of \(L L^*\) is obtained from it by applying \(L\) on the output factor. As \(L(I)=\rho_T=I/d\), this proves
\[
 0\preceq C_J\preceq c_J I,\qquad
 c_J=p_{k-j}/d,qquad \operatorname{rank} C_J\le\min(d^2,3^{2m}).
\]
The rank bound uses the product of the Kraus counts of \(L\) and \(L^*\).

Also \(\operatorname{Tr} C_J=p_j\). The normalized maximally entangled vector \(\Omega_T\) between the two copies has projector \(V_T^\Gamma/d\). Its expectation in \(C_J\) is \(\operatorname{Tr}(V_TF_J)/d=p_{k-j}/d\). This saturates the upper spectral bound, so \(\Omega_T\) is an eigenvector of eigenvalue \(c_J\).

## Rank and overlap intervals

Let \(A=C_J\), \(B=C_{S\setminus J}\), and let their fixed eigenvalues on \(\Omega_T\) be \(a,b\). Write their restrictions to \(\Omega_T^\perp\) as \(A_0,B_0\), with traces \(x,y\) and rank bounds \(r_A,r_B\) obtained by subtracting one from the preceding bounds. The two matrices have a common squared Frobenius norm \(n_J\) because partial transposition preserves this norm and \(F_{S\setminus J}=V_TF_J\). Apply the separate spectral bounds to both restrictions to bound \(n_J\).

For \(o_J=\operatorname{Tr}(AB)\), the fixed eigenvector contributes \(ab\). Positivity and the cap bounds give
\[
 ab+\max(0,ay+bx-ab(d^2-1))
 \ \le\ o_J\ \le\ ab+\min(ay,bx).
\]
The lower bound follows from positivity of the trace product of \(aI-A_0\) and \(bI-B_0\). The upper bound also satisfies \(o_J\le n_J\) by Cauchy–Schwarz.

The matrices \(A_0+B_0\) and \(A_0-B_0\) have rank at most \(\min(d^2-1,r_A+r_B)\). Their traces are \(x+y\) and \(x-y\), and their eigenvalue intervals are \([0,a+b]\) and \([-b,a]\). For a padded list of \(r\) real eigenvalues of trace \(s\) in \([\ell,h]\), the squared norm is at least \(s^2/r\). The upper bound is obtained by subtracting \(\ell\) from every eigenvalue and filling the resulting \([0,h-\ell]\) interval to its endpoints with at most one interior entry. The correction after undoing the shift is \(2\ell s-r\ell^2\). For rank zero and trace zero the squared norm is zero.

Because \((F_J\pm F_{S\setminus J})/2\) are the global even and odd swap components, their squared norms are \((n_J\pm o_J)/2\). Equivalently they are \(\|A\pm B\|_F^2/4\). The experiment intersects the intervals from both descriptions.

## Linear rows in the count law

For each \(k\), sum the spectral intervals over \(J\subseteq S\), with multiplicity \(\binom{k}{j}\) at each \(j\). Fourier Parseval gives
\[
 \sum_{J\subseteq S}\|Q_\pm F_J\|_F^2
 =2^k\sum_{r:\,(-1)^{|r|}=\pm1}\|M_r\|_F^2.
\]
Summing and subtracting the parity energies gives the total squared norm and the sum of \(o_J\), respectively.

Let \(y_{k,a}\) be the unconditional count moment selecting \(k-a\) trivial symmetric and \(a\) trivial antisymmetric labels. For a hypothetical AME state, now averaged over sites, \(6^{k-a}3^a y_{k,a}/\binom{11}{k}\) is the sum of \(\|M_r\|_F^2\) over words of weight \(a\) on a fixed \(S\). The four Parseval statistics are therefore signed sums of \(2^{k-a} y_{k,a}\), multiplied by \(6^k/\binom{11}{k}\). The checker uses the integer coefficients on \(y_{k,a}\) and moves the common multiplier to the right hand side. For \(k=11\) the intervals collapse to the fixed all-trivial result.

## Replay

The [experiment](../experiments/three_copy_fourier_choi.py) tests the 24 intervals on the recorded rational count law, with bounded refitting if the previous law fails. The checker reconstructs the rational support and checks the cumulative inequalities and equations.

    OPENBLAS_NUM_THREADS=1 python -B experiments/three_copy_fourier_choi.py \
      certificates/three_copy_factorized_ppt_extension.json \
      experiments/r04p-three-site-fourier.output.json \
      --verify experiments/r04q-fourier-choi-basis.output.json

## Exact result

The preceding law violates 18 boundaries across the 24 intervals. The first numerical run failed at crossover cleanup. A registered retry used tolerance `1e-7` to select a candidate basis and kept the exact acceptance equations and inequalities unchanged.

The retry produces an exact rational basis of 1,368 mass columns with 45 active larger-site rows. The replacement passes all 48 Choi inequalities and the cumulative count and Fourier-Gram constraints. An independent replay counts labeled subsets directly and checks 68 exact Choi matrices from three-qutrit GHZ and four-qutrit AME controls. For each matrix it verifies Kraus factorization, rank, eigenvalue cap, maximally entangled eigenvector, and the four spectral intervals.

The strengthened relaxation remains feasible for the fixed archived three-copy witness. Unrestricted AME(11,3) remains open. [Exact basis](../experiments/r04q-fourier-choi-basis.output.json) · [First run](../experiments/r04q-fourier-choi.output.json) · [Experiment and replay log](../results/experiments.jsonl)
