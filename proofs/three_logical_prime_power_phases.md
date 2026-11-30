# Modular Weyl exclusions for prime-power phase factors

Let \(f:\mathbb F_3^3\to\mathbb F_3\) be the ternary part of a full-support logical phase function. Consider an equal-magnitude state with coefficients
\[
 \omega^{f(x)}\zeta_{p^r}^{h(x)},\qquad \omega=e^{2\pi i/3},\quad p\ne3,
\]
where \(h\) is arbitrary. A modular Weyl graph for \(f\) gives an exclusion for every choice of the prime-power phase factor. The physical setting is an eleven-qutrit Clifford encoder with eight stabilizer ancillas, followed optionally by local unitaries. The reduction uses the [ternary orbit certificate](three_logical_ternary_phases.md) and the [length-eleven stabilizer exclusion](stabilizer.md).

## Reduction of the coefficients

For fixed \(p\ne3\), use the ring
\[
 R_p=\mathbb F_p[t]/(t^2+t+1).
\]
There is a reduction from \(\mathbb Z[\omega,\zeta_{p^r}]\) to \(R_p\) that sends \(\omega\) to \(t\) and every \(p^r\)-th root to one. For \(r\ge1\), take the primitive \(3p^r\)-th root \(\theta=\omega\zeta_{p^r}\). The identity
\[
 \Phi_{3p^r}(X)\Phi_3(X^{p^{r-1}})=\Phi_3(X^{p^r})
\]
reduces to \(\Phi_{3p^r}(X)=\Phi_3(X)^{p^r-p^{r-1}}\) modulo \(p\). Hence sending \(\theta\) to \(t\) defines the map. Expressing \(\omega\) and \(\zeta_{p^r}\) as powers of \(\theta\) with the appropriate exponents modulo three gives the stated images. For \(r=0\) the map is direct. The reduction intertwines complex conjugation with \(t\mapsto t^{-1}\). The argument uses a ring, so it also applies when \(t^2+t+1\) splits over \(\mathbb F_p\), as at \(p=7\).

The unnormalized Weyl expectation on a graph ray \((a,Aa)\) reduces to
\[
 \sum_x t^{f(x)-f(x+a)+(Aa)\cdot x}.
\]
If the ternary-phase numerator is \(u+v\omega\), the reduction is nonzero exactly when at least one of \(u,v\) is nonzero modulo \(p\). Thus a graph meeting that condition at all thirteen translation rays has all Weyl expectations nonzero over the complex numbers after every prime-power phase modification. The same proof works for unequal coefficients in \(\mathbb Z[\omega,\zeta_{p^r}]\) whose residues are exactly \(t^{f(x)}\), after normalizing the state.

The ternary graph-existence test modulo \(p\) descends to the same 833 affine orbits of quadratic phase classes. Adding a quadratic shifts a graph by a symmetric map and multiplies Weyl numerators by powers of \(t\), which are units. An affine coordinate change sends a symmetric graph to a symmetric graph and also introduces only unit phases.

## Exact modular results

For each representative the [modular checker](../experiments/logical_prime_power_phases.py) tests the 729 symmetric graph matrices using exact exponent counts. An [independent replay](../experiments/verify_logical_prime_power_phases.py) uses translation-line sums. It checks every recorded witness, and for every exception it checks all 729 graphs directly.

| Prime | Certified affine orbits | Certified quadratic phase classes | Total classes |
| ---: | ---: | ---: | ---: |
| 2 | 714 of 833 | 124,166,097 | 129,140,163 |
| 5 | 833 of 833 | 129,140,163 | 129,140,163 |
| 7 | 828 of 833 | 129,125,421 | 129,140,163 |

Every prime \(p\ge11\) works on all classes using the original ternary graph witnesses. To see this, split \(\mathbb F_3^3\) into lines of length three along a nonzero translation \(a\). The three exponents of a Weyl numerator on each line sum to zero modulo three. They are either all equal or a permutation of the field. Thus each line contributes either three times a cube root or zero. The resulting integers \(u,v\) are both multiples of three with absolute values at most 27. If a nonzero pair were both divisible by \(p\ge11\), a nonzero entry would have absolute value at least \(3p>27\).

In particular all equal-magnitude inputs with phases of order dividing \(3p^r\) are excluded for \(p=5\) and for every prime \(p\ge11\). At \(p=2\) the theorem includes arbitrary signs or higher dyadic factors on each of the certified ternary orbits. At \(p=7\) it includes arbitrary phase factors of order dividing \(7^r\) on the certified orbits. The modular exceptions record failure of this test. They leave 119 modulo-two and five modulo-seven orbits undecided under general phase modifications.

## Physical consequence

Adjoin the eight ancilla stabilizer directions to the certified graph. All nonidentity expectations on the corresponding eleven-dimensional isotropic space remain nonzero. Clifford encoding transports the space and preserves the magnitudes. The length-eleven distance exclusion guarantees a nonzero label of weight at most five, which is incompatible with a maximally mixed marginal containing its support. Physical local unitaries preserve the purity obstruction. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

For the equal-magnitude roots-of-unity family one can also bound the defect. Each nonzero Weyl numerator is a cyclotomic integer whose algebraic norm has absolute value at least one. Every embedding is a sum of 27 unit phases, hence has modulus at most 27. Keeping the original embedding and its conjugate in this product gives squared normalized Weyl modulus at least \(27^{-\varphi(3p^r)}\), where \(\varphi\) is Euler's totient. The worst five-site normalized defect is at least twice this value. For arbitrary signs in a certified orbit this specializes to \(2/729\).

    python -B -S experiments/logical_prime_power_phases.py \
      experiments/r05d-logical-ternary-phase-orbits.output.jsonl \
      --verify experiments/r05e-logical-prime-power-phases.output.json
    python -B -S experiments/verify_logical_prime_power_phases.py \
      experiments/r05d-logical-ternary-phase-orbits.output.jsonl \
      experiments/r05e-logical-prime-power-phases.output.json

General three-logical-qutrit encodings and unrestricted AME(11,3) remain open. [Modular witness table](../experiments/r05e-logical-prime-power-phases.output.json) · [Experiment and replay log](../results/experiments.jsonl)
