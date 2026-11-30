# A uniform phase-order bound for three logical qutrits

Let $\psi$ be an equal-magnitude pure state on three qutrits whose 27 relative computational phases are roots of unity. There is another such state $\psi'$ that preserves every zero Weyl expectation of $\psi$ and whose relative phases all have order dividing

$$
M=2^{24}3^{17}5^{10}7^9 11^7 13^7 17^6 19^6 23^6.
$$

In particular, for any fixed eleven-qutrit Clifford encoder with three logical inputs and eight stabilizer ancillas, the encoder produces an AME output from an equal-magnitude input with root-of-unity phases if and only if it does so from an input using $M$-th roots. There is a sharper scope-specific statement for ternary phases multiplied by dyadic factors. The ternary factor can stay fixed while the dyadic orders are reduced to at most $2^{24}$. [Prior dyadic exclusions](three_logical_dyadic_second_bits.md)

## Separate the prime factors

Write $G=\mathbb F_3^3$, $\omega=\exp(2\pi i/3)$, and $\psi(x)=z_x/\sqrt{27}$ with $z_x$ a root of unity. Choose a global phase so that $z_0=1$. Up to an overall nonzero factor, the Weyl expectation at $(a,b)$ is

$$
W_{a,b}(z)=\sum_{x\in G}z_x\,\overline{z_{x+a}}\omega^{b\cdot x}.
$$

Take a prime power $p^r$ exactly dividing a common order for the $z_x$, and write $z_x=w_x\zeta^{h_x}$, where $\zeta=\exp(2\pi i/p^r)$, $h_0=0$, and the orders of the $w_x$ are coprime to $p$. This factorization follows from the coprime primary decomposition of a finite cyclic group.

For a given ray, set $t_x=0$ if $p\ne3$ and take $t_x$ to be an integer representative of $b\cdot x$ if $p=3$. Each term of $W_{a,b}$ has the form $c_x\zeta^{D_x}$ with

$$
D_x=h_x-h_{x+a}+p^{r-1}t_x,\qquad
c_x=\begin{cases}
 w_x\overline{w_{x+a}}\omega^{b\cdot x} & p\ne3,\\
 w_x\overline{w_{x+a}} & p=3.
\end{cases}
$$

The coefficients lie in a cyclotomic field $K=\mathbb Q(\zeta_m)$ with $m$ coprime to $p$, since the Weyl character was included in $D_x$ for $p=3$. Over $K$, the minimal polynomial of $\zeta$ is still $\Phi_{p^r}$. Indeed, the field obtained by adjoining $\zeta$ is the cyclotomic field of order $mp^r$, and the degree ratio is $\varphi(mp^r)/\varphi(m)=\varphi(p^r)$.

## What an exact zero requires

For a ray with $W_{a,b}(z)=0$, reduce each $D_x$ to the interval from 0 to $p^r-1$. Write $q=p^{r-1}$ and split these integers into $u+jq$, with $0\le u<q$ and $0\le j<p$. Let $C_{u,j}$ be the sum of the coefficients $c_x$ in that sector. The polynomial with these $C_{u,j}$ as coefficients is divisible by

$$
\Phi_{p^r}(T)=1+T^q+\cdots+T^{(p-1)q}.
$$

The quotient has degree less than $q$. Thus for each residue group $u$, the $p$ numbers $C_{u,0},\ldots,C_{u,p-1}$ are equal. The converse follows by multiplying out the same polynomial.

If $p>27$, every group has at least one empty sector because there are only 27 terms. Its sector sums therefore all vanish. Dropping this prime component, by replacing every $z_x$ by $w_x$, preserves the zero. The argument applies to all zero rays at once.

For smaller $p$, choose a pivot $y$ in each nonempty group $u$ of each zero ray. For every other $x$ in that group, record the sector difference $\sigma_x\in\{0,\ldots,p-1\}$ determined by

$$
D_x-D_y\equiv q\sigma_x\pmod {p^r}.
$$

Keep all these comparisons, from all the original zero rays, in one integer system

$$
Ah\equiv p^{r-1} v\pmod {p^r}.
$$

Here $h$ has 26 coordinates after deleting the anchored origin. Each row of $A$ evaluates $h_x-h_{x+a}-h_y+h_{y+a}$. The corresponding entry of $v$ is $\sigma_x-t_x+t_y$. If the prime power is replaced by $p^{r'}$, retaining $A$ and $v$ makes the same comparison with $p^{r'-1}$ and leaves the desired sector difference unchanged. This also retains the Weyl character when $p=3$, since the new root raised to $3^{r'-1}$ is $\omega$.

A solution at the new modulus preserves each original zero ray. In fact, for one old group, factor out the new pivot power from all its terms. The remaining sum is $\sum_x c_x\exp(2\pi i\sigma_x/p)$, which is zero because the sector sums are equal. Each old group cancels separately, even if it shares a residue with another group at the new modulus.

## Bound the Smith invariants of the comparison matrix

Let $k$ be the integer rank of $A$. Each row is the difference of two oriented incidence rows on the 27 points. Multilinearity expresses a $k$-row minor as a sum of at most $2^k$ determinants of square submatrices of incidence matrices, with signs. Every such determinant is $0$ or $\pm1$. This follows by expanding along a row with at most one nonzero entry. If all rows have two entries, each row sum is zero and the determinant vanishes. Hence the absolute value of every $k$-row minor is at most $2^k$.

Modulo three, each of the three independent linear coordinate functions on $G$, anchored at zero, is in the kernel of $A$. Indeed its oriented difference depends only on $a$, so the comparison of two such differences vanishes. Thus the rank modulo three is at most 23. If $d_1,\ldots,d_k$ are the nonzero Smith invariants, their product $\Delta$ divides every maximal-rank minor and is divisible by $3^{\max(0,k-23)}$. These facts follow from the integer diagonal form and its reduction modulo three. Since there is a nonzero minor, for $p\ne3$,

$$
p^{\nu_p(d_i)}
\ \le\ p^{\nu_p(\Delta)}
\ \le\ \frac{2^k}{3^{\max(0,k-23)}}
\ \le\ 2^{23}.
$$

For $p=3$, the incidence bound alone gives $3^{\nu_3(d_i)}\le2^{26}$. The case $k=0$ has no nonzero invariant.

Use unimodular integer matrices $U,V$ to write $UAV$ in Smith form. At the original modulus its zero rows force $(Uv)_j=0\pmod p$ for every such row. This condition is independent of the root exponent. At a new exponent $r'$, the nonzero rows are solvable if $r'-1\ge\nu_p(d_i)$ for each invariant, because then $\gcd(d_i,p^{r'})$ divides $p^{r'-1}(Uv)_i$. Transforming any resulting solution back by $V$ gives an anchored phase assignment. The argument also covers the case of a matrix with no rows.

For each prime above 27, erase its component. For the remaining primes, leave the component alone when its exponent already fits the bound, and otherwise replace it by the stated smaller order. The bounds for $r'$ are one more than $\lfloor\log_p(2^{23})\rfloor$ when $p\ne3$ and one more than $\lfloor\log_3(2^{26})\rfloor$ when $p=3$. Apply these replacements successively. Each step preserves all previously vanishing expectations, so the final state has the claimed zero set inclusion and order dividing $M$. To obtain the fixed-ternary dyadic result, perform only the $p=2$ step and retain all $w_x=\omega^{f(x)}$.

## Consequences for exact AME tests

An eleven-qutrit state has all 462 five-site reductions maximally mixed exactly when the expectations of every nonidentity physical Weyl operator of weight at most five vanish. This follows from the Weyl operator basis on each five-site cut. Pulling any such operator through a fixed Clifford encoder gives, up to an overall Weyl phase, the product of one logical and one ancilla Weyl operator. The pulled-back expectation factors on the input. The ancilla state remains fixed under the phase replacements, so every physical Weyl zero survives as well. Normalization follows from the unchanged magnitude $1/\sqrt{27}$ and the unitarity of the encoder. Any following physical local unitaries preserve the AME property.

The order bound also preserves the property of having a zero in every logical Weyl graph. It gives a finite search space for the root-of-unity equal-magnitude family and for the fixed-ternary dyadic subfamily. With the global phase fixed, the full bound leaves $M^{26}$ assignments. Unrestricted pure-state existence remains open.
