# Finite spectral bounds, prediction losses and a reflection obstruction for AME(11,3)

**FE-09 · Version 1.0 · 14 December 2026**

Shubham Ware · ChatGPT 6.2 (AI contributor)

**Abstract.** We give finite criteria arising in the search for a pure eleven-qutrit state with all five-site marginals maximally mixed. A small third moment forces an exact rounded rank. Integral multiplicities constrain a second spectral problem. Four discrete moment bounds quantify prediction loss. Finally a single missing coordinate prevents extension of a rational assignment on 896 coordinates. These results leave unrestricted existence open.

**Scope.** The Lean statements below concern finite lists, probability laws, entries and scalar inequalities. Applications to quantum states use separate analytical reductions. The reflection example also uses a computational identification of the sampled equation. The verification record distinguishes these steps. This is a repository technical note, without a claim of priority or peer review.

## 1. Two finite spectral estimates

**Theorem 1 (rounded rank).** Let $z_1,\ldots,z_{729}\in[-1,1]$ with $\sum z_i=\sum z_i^2=243$. Write $c=\sum z_i^3/729$ and $r=\#\{i:z_i\le-1/4\}$. Then
$$
 c\ge0,\qquad |r-81|\le1296c .
$$
In particular $c<1/1296$ forces $r=81$. At zero every entry is either $-1$ or $1/2$.

**Proof.** Put $d(x)=(1+x)(x-1/2)^2$. Expanding gives $\sum d(z_i)=729c$, proving positivity and the zero case. The quadratic $q(x)=4(x-1/2)^2/9$ sums to 81. For $x>-1/4$, $q(x)\le16d(x)/9$. Below or at the threshold, $0\le1-q(x)=4(1+x)(2-x)/9$. Here $4(x-1/2)^2-(2-x)=(4x+1)(x-1)\ge0$. Thus the indicator differs from $q$ by at most $16d/9$. Sum and use integrality.

**Theorem 2 (integer multiplicity).** For any finite real list $y_i\ge-1$, there is a nonnegative integer $N$ such that
$$
 \left|\sum_i y_i^2-N\right|\le\frac{15}{4}\sum_i y_i^2(1+y_i).
$$

**Proof.** Count entries at most $-2/3$. For these, $1-y^2=(1+y)(1-y)$ and $1-y\le15y^2/4$. Else $1+y>1/3$. Sum the absolute pointwise errors. For $y_i=(x_i-u)/(1+u)$ with $u>-1$, a nonintegral sum of squares therefore forces a positive residual. The separate cut analysis [1] supplies that sum and the third- and fifth-moment substitutions.

## 2. Prediction on a Hamming grid

**Theorem 3.** Let $L$ be supported on integers from $0$ to $n$. Its first $s$ raw moments agree with a binomial variable of parameters $(n,2/3)$. For each row below, suppose $S\le 3^s p_*$ and the total loss satisfies $\ell\ge1-S$. Then $\Pr(L=0)\le p_*$ and the displayed loss bound holds. In the application $S$ sums at most $3^s$ success probabilities, each subject to the same cap.

$$
\begin{array}{c|cc|l|cc}
\text{extensions}&n&s&\text{roots}&p_*&\ell\ \text{at least}\\\hline
3&5&2&3,4&2/27&1/3\\
4&8&4&4,5,6,7&19/2835&16/35\\
5&9&4&4,5,7,8&1/210&43/70\\
6&10&4&5,6,8,9&1/243&2/3
\end{array}
$$

**Proof.** For the listed roots $R$, use $f(k)=\prod_{r\in R}(1-k/r)$. Adjacent pairs give nonnegative products at integers and $f(0)=1$. Its expectation is fixed by the given moments. Evaluating $3^{-n}\sum_{k=0}^n {n\choose k}2^k f(k)$ gives the displayed cap $p_*$. Now substitute in $1-3^s p_*$. The product-measurement argument leading to these hypotheses is in [2].

## 3. Erased squares and purity

**Theorem 4 (finite reductions).** Write a matrix in blocks $H_{uv}$ indexed by a register to be erased. Partial transpose on that register preserves the erased square, since
$$
 \sum_{u,v}H_{vu}H_{uv}=\sum_{u,v}H_{uv}H_{vu}.
$$

Let $X_{efuv},Y_{dbvu}$ be two complex marginal tables on $E,C$ and $B,C$ of dimensions $81,3$ and $243,3$. Assume their reductions on $C$ agree with a trace-one Hermitian matrix $H$. Consider the test
$$
 \sum_{u,v}X_{efuv}Y_{dbvu}=\delta_{ef}\delta_{bd}/243^2 .
$$
If $X$ and the $B$ marginal are flat, substitution proves the test. Conversely trace over $E$ to get $\sum_{u,v}H_{uv}Y_{dbvu}=\delta_{bd}/729$. Tracing over $B$ gives $\mathrm{Tr}(H^2)=1/3$, so $\|H-I/3\|_F^2=0$. Substituting back gives $\sum_uY_{dbuu}=\delta_{bd}/243$. For one pure tensor [3] identifies this contraction with an erased square divided by $243^2$. Taking one test per target $B$ thus covers all five-site marginals.

For the fixed-reference variant [4], suppose each reference cut $j$ has a matched test $m(j)$ and
$$
 D_j^2/8\le G_j\le L_{m(j)}\le D_j .
$$
Here $D$ is excess marginal purity, $L$ the normalized squared error of an erased square and $G$ the trace of the squared correlation Gram. Then $L_{m(j)}=0$ exactly when $D_j=0$, by the two outside inequalities. A trace-three spectrum $p_i\in[0,1]$ has purity three exactly when it consists of zeros and ones, since $\sum_i p_i(1-p_i)=0$ forces each term to vanish. The rank is then three. The matching, physical inequalities and purification used in [4] are analytical inputs.

**Theorem 5 (child-square minor).** For the centered vectors $V,U$ of [5], take as hypotheses $A\ge0$ and $At^2+2Bt+C\ge0$ for all real $t$, with
$$
 A=G_{VV},\quad B=a(v_{23}/9-t_3/27),\quad C=a(c_4/81-1/729).
$$
Then $B^2\le AC$. Indeed for $A>0$ evaluate at $-B/A$. For $A=0$ a nonconstant affine function takes negative values. The entry formulas for the six-copy Gram, including cross-erasure orthogonality, remain external to this finite implication.

## 4. A three-coordinate obstruction

**Theorem 6.** Write $x_j$ for the coordinate with key $(4,(0,0,0,0,0,7,7,9,9,9,j))$. Suppose
$$
 1+3^{14}(x_{16}-2x_{17}-x_{18}+x_{23})=0,\qquad x_{23}\ge3^{-15}.
$$
Then $x_{16}-2x_{17}-x_{18}\le-4/3^{15}$. In particular there is no choice of $x_{23}$ at the archived pins
$$
 (x_{16},x_{17},x_{18})=\left(
 \frac{13999507}{239148450000000},
 \frac{7622713}{239148450000000},
 \frac{416450837}{1594323000000000}\right).
$$

**Proof.** Solve the equation for the three-term expression and use the lower bound. At the pins, substitution of the smallest permitted fourth coordinate gives the exact residual $177187327/3000000000>0$. The residual increases in that coordinate.

**Interpretation.** Sample 29 (zero-based) and one reflection closure yield the hypotheses [6]. The earlier tests involved only supported coordinates. Adding the missing coordinate with its closure eliminates that point, even if all the other pins except these three are released. With these three values free the inequality remains necessary. Neither feasibility of the earlier tests nor failure at this point decides existence.

## Sources and verification

The six sources below are archived at commit a55b6ea in the AME-11-3 repository on GitHub.

1. [Integer spectral bounds](../proofs/six-copy-spectral-multiplicities.md) and [fractional refinement](../proofs/six-copy-spectral-fractional-mass.md).
2. [Prediction and packing](../proofs/five-site-prediction-packing.md).
3. [Balanced partial-transpose tests](../proofs/nested-partial-transpose-spectra.md).
4. [One-reference purity target](../proofs/fixed-reference-erasure.md).
5. [Erased child squares](../proofs/erased-child-square-gram.md).
6. [Supported point](../experiments/joint-fourier-fixed-support-positivity/README.md) and [raw obstruction](../experiments/joint-supported-full-positivity/README.md).

The [verification record](verification-december.md) maps the statements to Lean declarations and replay commands. See the [literature comparison](../literature/december-review.md) for related work.
