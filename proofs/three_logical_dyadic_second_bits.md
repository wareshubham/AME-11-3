# Next-bit dyadic Weyl constraints on three logical qutrits

For equal-magnitude three-logical-qutrit inputs, the next-bit test excludes 59 more orbits for twelfth-root phases and five more for arbitrary dyadic phase factors. Including the previous exclusions, twelfth-root phases are excluded on 827 of the 833 ternary phase orbits and arbitrary dyadic factors on 773. These results apply to eleven-qutrit Clifford encoders with eight fixed stabilizer ancillas, followed by arbitrary single-qutrit unitaries. [Prior low-bit proof](three_logical_dyadic_low_bits.md) · [Exact certificates](../experiments/r05h-logical-dyadic-second-bits.output.jsonl)

## Four affine equations on the next bit

Use logical coefficients $27^{-1/2}\omega^{f(x)}\zeta^{h(x)}$ on $x\in\mathbb F_3^3$, with $\omega=e^{2\pi i/3}$ and $\zeta$ primitive of order $2^r$. Fix $h(0)=0$ by a common phase. Write $h(x)=\ell(x)+2s(x)\pmod4$, with $\ell,s$ binary. For the ray $(a,b)$, set $y=x+a$ and $e(x)=f(x)-f(y)+b\cdot x$. Partition the 27 terms by $j=\ell(x)+\ell(y)\pmod2$. In either part, the sign bit of $h(x)-h(y)\pmod4$ is

$$
d_1(x)=s(x)+s(y)+g(x)\pmod2,\quad g(x)=(1-\ell(x))\ell(y).
$$

For either coordinate in the basis $1,\omega$, write $c_x$ for the corresponding coefficient of $\omega^{e(x)}$, in $\{-1,0,1\}$. Retain only the rays satisfying the first-order conditions at $\ell$. These conditions say that $\sum_{x\in j}c_x$ is even for both parts and both coordinates.

### Dyadic order four

For $r=2$, choose $\zeta=i$. The Weyl numerator splits as $A+iB$, with $A,B\in\mathbb Z[\omega]$ from parts 0 and 1. Because $i\notin\mathbb Q(\omega)$, exact vanishing requires all four integer coordinates to vanish. Within each part and coordinate the sum is $\sum_{x\in j}(-1)^{d_1(x)}c_x$. Reducing it modulo four and dividing the resulting even congruence by two gives the necessary affine equation

$$
\sum_{x\in j}c_x(s(x)+s(y))
\equiv \frac{1}{2}\sum_{x\in j}(-1)^{g(x)}c_x\pmod2.
$$

The four equations may leave some assignments. Exact arithmetic checks the corresponding four integer sums there.

### Dyadic orders eight and above

For $r\ge3$, send $\omega$ to $t$ and $\zeta$ to $1+\varepsilon$ in $\mathbb F_4[\varepsilon]/(\varepsilon^4)$, with $t^2+t+1=0$. To verify the map, $\theta=\omega\zeta$ generates the ring of coefficients and its cyclotomic relation reduces modulo two to $\Phi_3(\theta)^{2^{r-1}}=0$. At $t(1+\varepsilon)$, $\Phi_3$ evaluates to $t\varepsilon+t^2\varepsilon^2$, whose fourth power vanishes. The coprime orders recover the prescribed images of $\omega$ and $\zeta$ as powers of the image of $\theta$.

Write $d=h(x)-h(y)$. In this ring

$$
(1+\varepsilon)^d=1+j\varepsilon+d_1(x)\varepsilon^2+jd_1(x)\varepsilon^3.
$$

This holds also for negative $d$ since the power only depends on $d\bmod4$. Vanishing of the last two coefficients is equivalent to separate vanishing on each part, and consequently imposes

$$
\sum_{x\in j}c_x(s(x)+s(y))\equiv\sum_{x\in j}g(x)c_x\pmod2.
$$

These are necessary equations. Their survival supplies only a pair of low bits that the congruence cannot exclude.

## Exhaustion and independent verification

All 59 remaining orbits with complete archived lists of at most 256 first-order masks were tested. Their lists have 637 nonzero masks altogether. At a fixed mask, every symmetric Weyl graph must contain a zero ray for the input to block all graphs. A clause is the list of rays still eligible for that graph. Repeated clauses and clauses containing a smaller one can be discarded. A tree node picks a clause and branches over the distinct consistent affine intersections obtained by imposing one of its ray equations. An empty list of children proves that clause cannot be met. In the twelfth-root trees, a node for which the equations no longer separate any clause is checked by exact enumeration of the remaining signs.

The independent verifier rebuilds the 729 graphs from the symmetric matrices, evaluates $i^{h(x)-h(y)}$ and the truncated characteristic-two powers directly, and obtains the linear rows from single-coordinate flips. It uses elimination with opposite pivots to check every tree intersection, verifies the exact leaves, and checks each reported congruence survivor on all 729 graphs. [Generator](../experiments/logical_dyadic_second_bits.py) · [Verifier](../experiments/verify_logical_dyadic_second_bits.py) · [Registered budget](../experiments/r05h-logical-dyadic-second-bits.manifest.json)

| Case | Nonzero low masks excluded | Nonzero low masks surviving | Whole orbits newly excluded |
| --- | ---: | ---: | ---: |
| Twelfth roots | 637 | 0 | 59 |
| Higher dyadic orders by congruence | 263 | 374 | 5 |

When $\ell=0$, the state uses a smaller dyadic order. Starting from any putative blocker in an excluded orbit, repeat this descent until either a nonzero low mask appears or the input consists of sixth-root phases. The latter case has already been excluded on every orbit. In the first case, use the appropriate order-four or higher-order test. This extends the arbitrary-dyadic exclusion to representatives 7439, 7501, 7668, 8180, and 8576. The 54 other tested orbits still have congruence survivors at higher orders. Six residual orbits have truncated first-order lists and remain outside this experiment. [Sixth-root proof](three_logical_sixth_root.md)

A complete nonzero Weyl graph together with the eight ancilla stabilizers gives a maximal physical isotropic subspace. Danielsen's length-eleven classification requires a nonzero label of weight at most five in that subspace, contradicting maximal mixing. This step gives the scoped encoder exclusions above. The unrestricted AME(11,3) problem remains open. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

Run the independent check from the repository root.

    python -B -S experiments/verify_logical_dyadic_second_bits.py \
      experiments/r05g-logical-dyadic-low-bits.output.jsonl \
      experiments/r05h-logical-dyadic-second-bits.output.jsonl
