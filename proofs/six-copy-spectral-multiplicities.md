# Integer spectral bounds on the third and fifth partial-transpose moments

Let a pure AME(11,3) candidate have blocks of sizes \(a,b,c\le5\), with \(a\le b\). Write \(X=3^b\rho_{AB}^{T_B}\), \(D=3^{a+b}\), and \(t_r=D^{-1}\operatorname{Tr}(X^r)\). Every labeled cut of these sizes satisfies
\[
-I\preceq X\preceq I,\qquad t_0=1,\qquad t_1=3^{-a},\qquad t_2=3^{2b-11}.
\]
The operator norm bound follows from the two maximally mixed marginals. Partial transpose preserves the Hilbert–Schmidt norm, and purity identifies \(\operatorname{Tr}\rho_{AB}^2\) with \(3^{-c}\). [Partial-transpose norm proof](partial-transpose-cut-moments.md)

For \((a,b,c)=(2,4,5)\), these data give the necessary bound
\[
t_5\ \ge\ -\frac{32325532}{1660753125}.
\]
The probability measure on two spectral values minimizing the fifth moment at the prescribed mean and purity would need \(729/51\) eigenvalues at \(-1\). The integer constraint improves the probability-measure bound by at least \(169643/1660753125\). The earlier contraction assignment gives \(t_5=-1/27\) on this cut. The same bound applies after site averaging since the dimensions, trace and purity are fixed on every labeled cut.

## Bounds for all nine cut types

Let \(\mu=t_1\), \(s=t_2\), and put
\[
u=\frac{\mu+s}{1+\mu},\quad p=\frac{s-\mu^2}{1+2\mu+s},\quad
\delta=\frac{4(1+u)^3}{15D}\operatorname{dist}(Dp,\mathbb Z).
\]
The law with masses \(p,1-p\) at \(-1,u\) has first two moments \(\mu,s\). For each eigenvalue \(x_i\) of \(X\), set \(y_i=(x_i-u)/(1+u)\). Then \(y_i\ge-1\) and \(\sum_i y_i^2=Dp\). Let \(N\) count the indices with \(y_i\le-2/3\). For such indices,
\[
1-y_i^2=(1-y_i)(1+y_i)\le(15/4)y_i^2(1+y_i),
\]
since \((1-y)/y^2\) increases to \(15/4\) on \([-1,-2/3]\). For all other indices, \(y_i^2\le3 y_i^2(1+y_i)\). Apply the triangle inequality to \(|Dp-N|\) to obtain
\[
 D^{-1}\sum_i(x_i+1)(x_i-u)^2\ge\delta .
\]

The cubic \(x^3-(x+1)(x-u)^2\) has degree at most two, so its mean agrees with that of the two-point law. This proves
\[
t_3\ge (1-p)u^3-p+\delta .
\]
For the fifth moment set \(q(x)=x^2+(2u-1)x+3u^2-2u+1\). The difference \(x^5-(x+1)(x-u)^2 q(x)\) has degree at most two. Completing the square gives \(q(x)=(x+u-1/2)^2+2u^2-u+3/4\), so
\[
t_5\ge (1-p)u^5-p+(2u^2-u+3/4)\delta .
\]
Applying the same argument to \(-X\) gives upper bounds by substituting \(-\mu\) and negating the resulting lower bounds. Without the integer-dimension constraint the two-point laws attain the corresponding bounds with \(\delta=0\). The extra terms proved here are guaranteed improvements. Sharpness subject to integer multiplicities is open.

## Six-copy consistency checks

For \(t=(t_0,\ldots,t_6)\), the matrices
\[
(t_{i+j})_{i,j=0}^3,\quad
(t_{i+j}-t_{i+j+2})_{i,j=0}^2,\quad
(t_{i+j}\pm t_{i+j+1})_{i,j=0}^2
\]
are positive semidefinite. Their quadratic forms are means of polynomial squares weighted by \(1,1-x^2,1\pm x\), respectively. These four tests are linear matrix inequalities and survive averaging over sites.

Each trace can be evaluated using \(r\) copies of the pure state. On \(A\) use an \(r\)-cycle, on \(B\) its inverse and on \(C\) the identity. Closing the indices gives \(\operatorname{Tr}[(\rho_{AB}^{T_B})^r]\). The normalization factor is \(3^{rb-a-b}\). After reduction these traces use 31 distinct nonconstant contraction variables across the nine choices of retained pair sizes. The same variable carries the same value everywhere it occurs. [Calculations, controls and scope](../experiments/six-copy-spectral-moments/README.md)
