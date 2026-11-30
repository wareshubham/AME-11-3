# Four-copy constraints from common product postselection

The [paired-swap count law](four-copy-paired-swap-positivity.md) of a hypothetical pure AME(11,3) state obeys additional constraints when the four copies are projected onto the local fully symmetric irrep on a set of sites. Both copy pairs then use the same postselected state. This gives exact marginal equations and positive semidefinite constraints on the same nine-outcome probabilities.

## Paired swap matrix

Fix a set \(S\) of \(k\) sites. Draw independent Haar unit qutrits on \(S\) and write their tensor product as \(x\). For the hypothetical state \(\psi\), put \(v_x=(\langle x|\otimes I)\psi\) and \(X=\|v_x\|^2\). For \(A\subseteq S^c\), let \(r_A(x)\) be the unnormalized probability of outcome \(A\) when the local two-copy swaps on \(v_x^{\otimes2}\) are measured, with \(A\) listing the antisymmetric sites. Each \(r_A\) is nonnegative, and \(\sum_A r_A=X^2\). Let \(p_a\) denote the exact probability of a given labeled two-copy swap pattern of weight \(a\). [Two-copy probabilities](two-copy-projectors.md)

For four copies, measure the fully symmetric irrep \((4)\) on \(S\) and the two swap patterns \(A,B\) on \(S^c\). Denote this joint probability by \(M_{AB}(S)\). The Haar averages of the two-copy and four-copy local product projectors are \(P_{\mathrm{sym},2}/6\) and \(P_{\mathrm{sym},4}/15\), respectively. The two pairs in the postselected vector are independent given \(x\), so
\[
\mathbb E[r_A]=6^{-k}p_{|A|},\qquad
M_{AB}(S)=15^k\mathbb E[r_A r_B].
\]
The first equation counts the full two-copy swap pattern in which every site of \(S\) is symmetric. The second follows by writing the \(k\) four-copy local symmetric projectors as independent Haar integrals. Therefore, with \(p=(p_{|A|})_{A\subseteq S^c}\),
\[
M(S)\succeq (5/12)^k pp^{\mathsf T}.
\]
This follows from the covariance matrix of \(r=(r_A)\), and survives averaging over sites. Equivalently, every chosen rational quadratic form in this matrix inequality gives a linear inequality on the count law. Taking the coordinate for \(A\) gives \(M_{AA}(S)\ge (5/12)^k p_{|A|}^2\).

For \(k\le5\), AME implies \(X=3^{-k}\) for every \(x\). The normalized conditional state \(v_x/\sqrt X\) is pure and \((5-k)\)-uniform. Its marginal on \(T\subseteq S^c\) with \(|T|\le 5-k\) is obtained by contracting the maximally mixed \(S\cup T\) marginal against \(|x\rangle\langle x|\) and dividing by \(X\). The complementary purity identity for the conditional pure state also covers \(|T|\ge6\). Hence for either range of \(|T|\),
\[
\sum_{B\subseteq S^c} (-1)^{|B\cap T|} M_{AB}(S)
=(5/18)^k p_{|A|}\,3^{-\min(|T|,\,11-k-|T|)}.
\]
Indeed the signed sum of \(r_B(x)\) is the exchange expectation for \(T\), which is \(X^2\) times the conditional purity on \(T\). In particular \(T=\varnothing\) gives the row sums
\[
\sum_{B\subseteq S^c} M_{AB}(S)=(5/18)^k p_{|A|}.
\]
For any \(k\), one has \(X\le C_k=\min(3^{-\min(k,11-k)},3^{5-k})\). The first bound is the largest eigenvalue of the \(S\) marginal. The second follows by completing \(x\) to a product basis and summing the [product-overlap cap](product-overlap.md) \(3^{-6}\) over the \(3^{11-k}\) outcomes on \(S^c\). It follows that
\[
\sum_{B\subseteq S^c} M_{AB}(S)\le (5/2)^k C_k^2 p_{|A|}.
\]

## Exact coefficients in the count model

Let \(q_m\) be the site-averaged nine-outcome count law and \(m_0\) the count of \(((4),++)\). On \(S^c\) write the four sign counts as \(r=(r_0,r_1,r_2,r_3)\) in order \(++,-+,+-,--\). They are determined by \(A,B\) through \(r_1=|A\setminus B|\), \(r_2=|B\setminus A|\), and \(r_3=|A\cap B|\). Put \(r'=(r_0+k,r_1,r_2,r_3)\). In the site-averaged law,
\[
M_{AB}(S)=\frac{1}{\binom{11}{r'}}
\sum_{m:\,\mathrm{sign}(m)=r'}q_m\,
       \frac{\binom{m_0}{k}}{\binom{r_0+k}{k}}.
\]
The multinomial coefficient counts sign words with counts \(r'\). Conditional on a fixed sign word, the \(m_0\) fully symmetric irrep labels are uniformly placed among its \(r_0+k\) sites with sign \(++\). This gives the binomial ratio. For a fixed \(A\) of size \(a\), there are \(\binom a{r_3}\binom{11-k-a}{r_2}\) choices of \(B\) for each row shape, giving the row sums using rational coefficients without enumerating the full matrix.

## Testing the whole covariance matrix

Let \(r=11-k\). Odd antisymmetric counts vanish, and the averaged covariance matrix is invariant under \(S_r\) on the complement sites. On the slice of subsets \(A\) with \(|A|=a\), define, for \(j\le\min(a,r-a)\),
\[
v_j^{(a)}(A)=\prod_{\ell=1}^{j}
\bigl(\mathbf 1_{2\ell-1\in A}-\mathbf 1_{2\ell\in A}\bigr).
\]
The orbit spans of these vectors give the inequivalent irreducible components of that slice. To see this, use the adjacency operator that replaces one element of \(A\) by an element outside \(A\). On \(v_j^{(a)}\) its eigenvalue is \((a-j)(r-a-j)-j\). When \(A\) includes one site from each of the \(j\) pairs, an exchange inside one pair negates the value and an exchange on unpaired sites preserves it. All other exchanges give zero. When \(A\) has an empty or full pair, the values cancel in pairs by that transposition. The eigenvalues are distinct, giving at least \(\min(a,r-a)+1\) nonzero invariant subspaces. The commutant has exactly that dimension, because ordered pairs of \(a\)-subsets are classified by their intersection size. Thus the orbit spans exhaust the slice, have scalar endomorphisms, and are pairwise inequivalent.

The incidence map \(f\mapsto[A\mapsto\sum_{D\subseteq A,\ |D|=j}f(D)]\) intertwines the permutation action and sends \(v_j^{(j)}\) to \(v_j^{(a)}\). Consequently the degree-\(j\) subspaces in different slices are copies of the same irreducible representation. As \(j\) varies these representations are inequivalent, since any two degrees present occur together in the slice of size \(\lfloor r/2\rfloor\). For any invariant symmetric real covariance matrix \(C\), positivity is therefore equivalent to positivity of the small matrices
\[
\bigl((v_j^{(a)})^{\mathsf T} C v_j^{(b)}\bigr)_{a,b},
\]
one per \(j\), with \(a,b\) ranging over the allowed even sizes. Dividing each basis vector by any positive rational factor leaves the test equivalent. If a matrix fails positivity, a rational direction of negative quadratic form gives a linear inequality in the original probabilities.

For computing each entry, suppose the selected sides of \(c\) of the paired positions agree between \(A\) and \(B\). There are \(2^j\binom jc\) ordered choices with sign \((-1)^{j-c}\). If their unpaired parts intersect at \(d\) sites, the total intersection has size \(c+d\). The number of unpaired choices is
\[
\binom{r-2j}{a-j}\binom{a-j}{d}\binom{r-j-a}{b-j-d}.
\]
These multiplicities evaluate the compressed matrices using the count coefficients above. The rank-one covariance offset contributes only for \(j=0\), since for \(j>0\) the vector sums to zero.

## Scalar fourth-moment bounds

The probability \(F_k\) of the fully symmetric irrep on \(S\) is
\[
F_k=15^k\mathbb E[X^4]
=\sum_m q_m\frac{\binom{m_0}{k}}{\binom{11}k}.
\]
Set \(Y_k=3^k X\). Its mean is one, and its second moment is the fixed rational number
\[
v_k=\mathbb E[Y_k^2]=(3/4)^k
\sum_{j=0}^k\binom kj\,3^{-\min(j,11-j)}.
\]
For the second moment, expand the \(k\) two-copy symmetric projectors into local swaps and use the purity of the swapped sites. Convexity, or Hölder interpolation between the first and fourth moments, gives \(\mathbb E[Y_k^4]\ge v_k^3\). There is also an exact upper bound. Let \(B=3^k C_k\). When \(B>1\), put \(a=(B-v_k)/(B-1)\) and \(t=(1-a)/(B-a)\). Since \(0\le Y_k\le B\), one has \(1\le v_k\le B\). The polynomial
\[
(B-y)(y-a)^2(y+B+2a)
\]
is nonnegative on \([0,B]\). Its leading coefficient is \(-1\) and its cubic coefficient is zero, so it bounds \(y^4\) by a quadratic. A two-point law with mass \(t\) at \(B\) and mass \(1-t\) at \(a\) has mean one and second moment \(v_k\), and attains that quadratic bound. Thus \(\mathbb E[Y_k^4]\le (1-t)a^4+tB^4\). For \(B=1\), \(Y_k=1\) almost surely. These give rational linear bounds on \(F_k=(15/81)^k\mathbb E[Y_k^4]\).

If the sites are added in a fixed order, \(Y_k\) is a martingale under the independent local Haar draws because averaging the next one-site projector gives \(I_3/3\). For \(x,y\ge0\),
\[
y^4-x^4-4x^3(y-x)=(y-x)^2(y^2+2xy+3x^2)\ge (y-x)^4.
\]
The first-order term has mean zero at \(x=Y_k,y=Y_{k+1}\). The second moment of the increment is \(v_{k+1}-v_k\), so Cauchy–Schwarz gives
\[
(81/15)^{k+1}F_{k+1}-(81/15)^k F_k\ge (v_{k+1}-v_k)^2.
\]
These constraints use the same count law across all postselection sizes and apply to unrestricted pure states satisfying the AME marginals.
