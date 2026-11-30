# Shadow bounds on the parent ground-space sectors

For any hypothetical pure AME(11,3) state, every sector of its six-site parent ground space has five-site rank at least six. Thus the ground-space dimension is at most **40**. The smallest positive eigenvalue of the normalized parent Hamiltonian is at most $245/516$. A sector whose five-site supports contain the restrictions of a single product vector has rank at least 34. [Ground-space structure and eigenvalue trials](parent-ground-algebra.md)

## Purities of an orthogonal sector split

Let $\psi$ be a normalized pure AME(11,3). Choose a sector of rank $r$. The same argument works for a union of sectors with total rank $r$. Form $\alpha$ by projecting $\psi$ onto this sector or union and normalizing. Let $\beta$ be its normalized coherent complement, and put $p=r/243$. Then $\psi=\sqrt p\,\alpha+\sqrt{1-p}\,\beta$. The sector weight and the five-site ranks follow from the faithful representations of the ground algebra on every five-set. If the chosen sector is the whole ground space, its rank is 243. For the rank bound it therefore suffices to consider $2\le r\le121$, using the previous exclusion of rank one.

The $\alpha,\beta$ marginals have orthogonal supports on every subset of at least five sites. The cross operator $|\alpha\rangle\langle\beta|$ has zero partial trace onto any subset of at most six sites, since its complement reads the sector. Hence $p\rho^\alpha_T+(1-p)\rho^\beta_T=I/3^{|T|}$ for $|T|\le5$. Write $u_t$ for the average over $t$-site sets $T$ of $\operatorname{Tr}[(\rho^\alpha_T)^2]$ and $x_t$ for that of $\operatorname{Tr}(\rho^\alpha_T\rho^\beta_T)$. Set $e=1/r$. Purity gives $u_t=u_{11-t}$, $u_0=1$, and flat sector supports give $u_5=e$. The cross values satisfy

$$
z_t:=\frac{1-p}{p}x_t=
\begin{cases}
243e\,3^{-t}-u_t & 0\le t\le4,\\
0 & 5\le t\le11 .
\end{cases}
$$

## An exact inverse-rank certificate

For any self or cross purity word $y_t$ of two eleven-qutrit states, define

$$
S_j(y)=\sum_{t=0}^{11}K_t(j)y_t,\qquad
K_t(j)=\sum_{k=0}^{t}(-1)^k\binom jk\binom{11-j}{t-k}.
$$

Binomial coefficients outside their range are zero. The quantity $2^{-11}S_j(y)$ is the average probability of a specific antisymmetric-site pattern over the patterns with $j$ antisymmetric sites, obtained by measuring the local swap projectors on the two states. Expanding the projectors gives the formula, so each $S_j(y)\ge0$. This applies to $u$ and to $z$, since the scale on the cross word is positive.

Define the exact-support Weyl coefficient sum per support at weight $j$ by

$$
A_j(y)=\sum_{t=0}^j(-1)^{j-t}\binom jt 3^t y_t.
$$

For $u$, this is nonnegative by the local Weyl basis purity identity and inclusion-exclusion to isolate exact supports. For the reversed word $z^\mathrm{rev}_t=z_{11-t}$, it is nonnegative by the full Weyl twirl on a $t$-site subset. In the latter case the cumulative sum of squared Weyl transition amplitudes between $\alpha$ and $\beta$ on that subset is $3^t$ times their marginal overlap on the complementary subset, with the same scale factor as in $z$.

For completeness, the registered relaxation also imposes $3^{-t}\le u_t\le1$ and $e/3^{5-t}\le u_t\le3^{5-t}e$ for $1\le t\le4$. These follow from dimension, the rank bound after tracing $5-t$ sites out of a rank-$r$ projection, and the operator upper bound obtained by tracing that projection divided by $r$. With $1/121\le e\le1/2$, the whole system is linear in $(u_1,u_2,u_3,u_4,e)$.

The following exact identity is a positive combination of those rows.

$$
\frac{4175}{21681}-e
=\frac{3071}{14454}S_9(z)
+\frac{65605}{1850112}S_{10}(u)
+\frac{2649}{51392}S_4(u)
+\frac{71185}{616704}S_8(u)
+\frac{115}{693792}A_8(u).
$$

In particular $e\le4175/21681<1/5$, so integer $r$ is at least six. Since the sector ranks sum to 243, there can be at most 40 sectors. The exact primal in the certificate attains this inverse-rank bound in the specified real linear relaxation. The verifier rebuilds the shadow coefficients from subsets and the Weyl coefficients by triangular inversion. Both supplied rational rank-five profiles failed weight-eight and weight-nine self Weyl positivity. The exact primal is a feasibility witness for the relaxation. [Exact primal and dual](../experiments/r04j-parent-sector-shadows.output.json) · [Independent verifier](../experiments/verify_parent_sector_shadows.py) · [Registered run](../experiments/r04j-parent-sector-shadows.manifest.json)

## A stronger bound for a common product vector

Suppose a sector of rank $r$ has a normalized product vector whose restriction to every five-set lies in that sector's marginal support. Measure the corresponding eleven local rank-one projectors in the dephased ensemble of sectors, which has the same five-site marginals as $\psi$. Let $L$ count the hits. Every other sector excludes five simultaneous hits, so $\Pr(L\ge5)\le r/243$. By five-site maximal mixing the first five binomial moments of $L$ are those of $\operatorname{Bin}(11,1/3)$.

For each integer $0\le x\le11$, the polynomial

$$
P(x)=-\tfrac1{14}\binom x3+\tfrac27\binom x4-\tfrac{13}{42}\binom x5
$$

is bounded above by $\mathbf 1_{x\ge5}$. Its binomial expectation is $473/3402$. Thus $r/243\ge473/3402$, and $r\ge34$. The verifier checks this pointwise comparison and expectation exactly.

## A positive-gap upper bound

For a sector $\alpha$ define its total one-site impurity $U=11(1-u_1)$. The following second shadow identity, with $a=u_1$, supplies the bound needed at rank six.

$$
\frac{135S_4(u)+345S_8(u)+76S_{10}(u)}2
+260S_9(z)=8(37-23a-144e).
$$

The nonnegative left-hand side at $r=6$ gives $a\le13/23$, hence $U\ge110/23$. For $r\ge7$, measure on each site a top-eigenvalue projector of the sector marginal, and sort its miss probabilities as $q_1\le\cdots\le q_{11}$. The five-site marginal is a rank-$r$ projection divided by $r$, so the all-hit probability on any five-set is at most $1/7$. The union bound gives $\sum_{i=1}^5q_i\ge6/7$. If $K$ is the total number of misses, the conditional probability of all hits on a uniform five-set is $\binom{11-K}{5}/462$. This is at least $(19-5K)/33$ for each integer $K$ from zero through eleven. Averaging gives $\sum_i q_i\ge20/7$.

The local impurity is at least $q_i$ because the purity is bounded above by the largest eigenvalue. It is at least $2q_i(1-q_i)$ for $q_i\le1/2$ by bounding the sum of squares of the remaining eigenvalues. Put $s=q_5$ and $t=9/35$.

- If $s\le t$, the first five sites each contribute at least $q_i+(1-2t)q_i$, giving $U\ge20/7+(1-2t)6/7=802/245$.
- If $t\le s\le1/2$, the last seven sites each contribute at least $2s(1-s)$, including any site with $q_i>1/2$. The first four contribute at least $6/7-s$. The resulting concave quadratic $13s-14s^2+6/7$ is minimized at an interval endpoint, and both endpoint values exceed $802/245$.
- If $s>1/2$, the last seven sites alone contribute at least $7/2$.

Thus every sector has $U\ge802/245$. Summing the 88 one-site Weyl trial energies gives 36 as in the [parent ground-space proof](parent-ground-algebra.md#upper-bound-on-the-positive-gap). Their summed squared component perpendicular to the ground space is $66+3\sum_j(r_j/243)U_j$. The normalized parent Hamiltonian therefore has smallest positive eigenvalue at most $36/(66+3(802/245))=245/516$. Ground-space uniqueness and unrestricted AME(11,3) existence remain open.

Verify the finite arithmetic from the repository root.

    python -B -S experiments/verify_parent_sector_shadows.py \
      experiments/r04j-parent-sector-shadows.output.json
