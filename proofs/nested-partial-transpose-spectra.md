# Flat nine-site marginals of a squared partial transpose

Suppose eleven qutrits are in a pure AME state. Trace out any one qutrit, divide the remaining ten into two sets \(A,B\) of five, and set \(X=243\rho_{AB}^{T_B}\). Then for **each** of the ten individual sites \(j\),
\[
\operatorname{Tr}_j X^2=I_{(AB)\setminus j}.
\]
Thus \(X^2/3^9\) is a density operator with every nine-site marginal maximally mixed. Equivalently, in an orthogonal tensor-product operator basis consisting locally of the identity and traceless matrices, every nonidentity coefficient of \(X^2\) has support on all ten sites.

## Erasing one site

More generally let \(|B|=5\) and \(1\le |A|\le5\), and pick \(j\in A\). Write \(A_0=A\setminus\{j\}\), \(D=B\cup\{j\}\), and let \(C\) contain the other sites. The complement \(A_0 C\) of \(D\) has five sites and density \(I/243\). Schmidt decomposition across this cut gives an isometry \(V:A'_0 C'\to D\) such that the global state is the image of two normalized maximally entangled pairs on \(A_0 A'_0\) and \(C C'\). The range projector is \(P_D=243\rho_D\). If \(Z=243\rho_{A_0 D}^{T_D}\), the partial transpose of the first Bell density is a swap divided by \(d_{A_0}\), and the normalized identity on \(C'\) contributes \(1/d_C\). Squaring therefore gives
\[
Z^2=I_{A_0}\otimes P_D^{T},\qquad \operatorname{Tr}_j Z^2=I_{A_0 B}.
\]
Here \(d_{A_0}d_C=243\) and \(\operatorname{Tr}_j P_D=243\rho_B=I_B\).

For any operator \(H\) on a system and a site \(j\), write \(H=\sum_{u,v} H_{uv}\otimes|u\rangle\langle v|\). The partial traces of \(H^2\) and \((H^{T_j})^2\) both equal \(\sum_{u,v} H_{uv}H_{vu}\), by exchanging dummy indices. Since \(X=Z^{T_j}\), this proves the stated identity for \(j\in A\). When both blocks have five sites, interchanging them changes \(X\) by a full transpose. This gives the result for \(j\in B\) as well.

## A converse on a single pure tensor

There is an exact existence criterion. For **each** five-site set \(B\), choose any one of the remaining sites as \(C\). Set \(A=(BC)^c\), choose any \(j\in A\), and let \(E=A\setminus\{j\}\). The choices can be made in advance. A normalized pure eleven-qutrit tensor is AME if and only if all 462 of the following operators equal the identity:
\[
 F_{B,C,j}=\operatorname{Tr}_j[(243\rho_{AB}^{T_B})^2].
\]
In particular the erasure directions for the converse can be chosen independently for different target sets \(B\).

For sufficiency, fix one of the tests and suppose \(F_{B,C,j}=I_{EB}\). Taking its trace and using invariance of the Hilbert–Schmidt norm under partial transpose yields
\[
 3^9=243^2\operatorname{Tr}\rho_{AB}^2
     =243^2\operatorname{Tr}\rho_C^2 .
\]
The single qutrit \(C\) has purity \(1/3\), hence \(\rho_C=I/3\). The nonzero spectrum of \(\rho_{AB}\) now consists of three copies of \(1/3\), so \(\rho_{AB}^2=\rho_{AB}/3\). Tracing the test over \(E\) gives
\[
 3^4 I_B = 243^2\operatorname{Tr}_A[(\rho_{AB}^{T_B})^2]
         = 243^2(\operatorname{Tr}_A\rho_{AB}^2)^T
         =3^9\rho_B^T .
\]
The middle identity follows by writing \(\rho_{AB}^{T_B}=(\rho_{AB}^{T_A})^T\) and using the blockwise partial-trace identity on the entire system \(A\). Consequently \(\rho_B=I/243\). Applying this argument to all 462 choices proves sufficiency. Necessity follows from the erasure theorem above.

The same argument for a single test certifies the marginal of its target block \(B\) and the omitted site \(C\). To see why the choice of target matters, split \(B=B_0B_1\) with four and one sites respectively. Take maximally entangled pairs on \(E B_0\) and \(C B_1\), and put \(j\) in a pure state. Then \(X^2=I_{EB}\otimes |0\rangle\langle0|_j\). This test passes even though the five-site marginal on \(A=Ej\) has a pure factor.

## Direct contraction with the omitted site

The erasure can also be evaluated using two ordinary marginals of a pure tensor. Suppress the factor \(243^2\), use the basis order \(E,j,B,C\) for its amplitudes, and write \(e,f\) for indices of \(E\) and \(b,d\) for indices of \(B\). Then
\[
 \frac{(F_{B,C,j})_{eb,fd}}{243^2}
  =\sum_{u,v}(\rho_{EC})_{eu,fv}\,(\rho_{BC})_{dv,bu}.
\]
This formula holds for arbitrary normalized pure states and arbitrary choices of local basis. To derive it, transpose \(jB\) in place of \(B\), which preserves the traced square. Before the sums over \(u,v\), the contracted expression factors as
\[
 \left(\sum_{k,l}\psi_{e k l u}\overline{\psi_{f k l v}}\right)
 \left(\sum_{g,h}\psi_{g h d v}\overline{\psi_{g h b u}}\right).
\]
These are the two displayed reduced-matrix entries. For an AME state \(\rho_{EC}=I/243\) and \(\rho_B=I/243\), which gives the forward erasure theorem directly. Independently chosen spectral laws lack these shared amplitudes, so the sufficiency proof applies only after a common tensor is supplied. [Exact complex-amplitude controls](../experiments/nested-partial-transpose/converse_control.py)

## Neighboring spectra

Let a child have block sizes \(a\le b\le5\), with \(c=11-a-b\le5\). On adding a site \(j\) from the complement, the two possible parent partial transposes differ by \(T_j\) before scaling. Let \(x\) denote a spectral value of \(X=3^b\rho_{AB}^{T_B}\). Let \(y_s\) denote a spectral value of a parent scaled by \(3^{e_s}\), where \(e_s\) is the larger of the two retained-side Schmidt exponents \(\min(k,11-k)\). Put \(h_s=3^{e_s-b-1}\). The marginal norm bound, or the preceding isometry for a six-site side, places all these spectra in \([-1,1]\).

For spectral projectors \(P_x,Q_y\) of the child and chosen parent, the normalized trace of \((P_x\otimes I_j)Q_y\) is nonnegative. Summation recovers each normalized spectral law. Taking the normalized partial trace first gives
\[
\mathbb E[y_s\mid x]=h_s x,\qquad
 h_0^{-2}\mathbb E[y_0^2\mid x]=h_1^{-2}\mathbb E[y_1^2\mid x].
\]
The second equality uses the partial-trace square identity above. For \(b=5\) both parent scales equal 243. The erasure result strengthens it to \(\mathbb E[y_s^2\mid x]=1/3\) in both arms. These are linear identities in the joint laws after multiplication by the child mass. Sampling a uniform relabeling of sites hence gives the same identities for site-averaged laws, with one common marginal for every occurrence of the same size type.

For the mixed moment of \(x^p y^q\), use \(p+q\) ket copies and their conjugates. The old blocks carry a full cycle and its inverse, the added site carries a cycle on the \(q\) parent copies, and the other sites carry the identity. Reverse the added cycle when that site is transposed. Tracing produces the two-operator moment even when the operators do not commute. For \(q>0\) the normalization factor is \(3^{bp+e_s q-a-b-1}\). For \(q=0\) tracing out the added identity supplies an additional factor of three.

These joint laws make the moment matrix through degree three positive, as well as the matrices weighted by the box inequalities. Another necessary test uses the nonnegative function \(D(t)=\mathbb E[(y_s-t)_+-(h_s x-t)_+]\), by conditional Jensen. Integrating against \(t^i\) over \([-1,1]\) gives \(\int t^iD(t)\,dt=(\mathbb E y_s^{i+2}-\mathbb E(h_s x)^{i+2})/((i+1)(i+2))\), since the zeroth and first moment differences vanish. The unweighted and interval-weighted moment matrices of this density are positive. [Bounded tests and certificates](../experiments/nested-partial-transpose/README.md)

## A consequence for cubic and quartic moments

For \(|B|=5\), put \(a=|A|\), \(n=a+5\) and use normalized trace \(\tau\) on these \(n\) sites. Let \(T=A\) when \(a<5\) and let \(T=AB\) when \(a=5\). Write \(m=|T|\). For any one site, discarding that site by normalized partial trace and then embedding with the identity defines a Hilbert–Schmidt orthogonal projection \(E_j\). These projections commute. By the erasure result, \(X^2-I/3\) lies in the range of \(P=\prod_{j\in T}(I-E_j)\). The Hilbert–Schmidt Cauchy inequality yields
\[
\left(\tau X^3-3^{-a}/3\right)^2\le
 K_a\left(\tau X^4-1/9\right),\quad
 K_a=\sum_{j=0}^m(-1)^j {m\choose j}\,3^{10-n-j-\min(n-j,11-n+j)}.
\]
Indeed \(K_a=\langle X,PX\rangle\). Each term in its expansion erases \(j\) sites. The reduced partial transpose has the same squared Hilbert–Schmidt norm as the untransposed reduction, whose purity is \(3^{-\min(n-j,11-n+j)}\). The other power of three accounts for the normalized trace and the scaling of \(X\). The other factor in Cauchy's inequality is \(\|X^2-I/3\|_2^2=\tau X^4-1/9\). The bound survives site averaging by convexity of the square on the left.
