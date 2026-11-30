# First-order dyadic Weyl constraints on three logical qutrits

**Result.** The [modulo-two Weyl test](three_logical_prime_power_phases.md) and the first-order test below exclude arbitrary dyadic phase factors on 768 of the 833 ternary phase orbits. In the 65 remaining orbits, any blocking input must have its lowest nonconstant dyadic bit in a finite, exactly counted set. This is a necessary condition for the [rank-eight Clifford family](three-logical-weyl.md), meaning eleven-qutrit encoders with eight fixed stabilizer ancillas.

## First-order reduction

Use the equal-magnitude input with coefficient \(\omega^{f(x)}\zeta^{h(x)}\) at \(x\in\mathbb F_3^3\), where \(\omega=e^{2\pi i/3}\), \(\zeta\) has order \(2^r\), and \(r\ge2\). Normalize the common dyadic phase so that \(h(0)=0\). Let \(\ell(x)=h(x)\bmod2\). Consider the ring
\[
 R=\mathbb F_4[\varepsilon]/(\varepsilon^2),
 \qquad t\in\mathbb F_4,\qquad t^2+t+1=0.
\]
There is a map from \(\mathbb Z[\omega,\zeta]\) to \(R\) that sends \(\omega\) to \(t\) and \(\zeta\) to \(1+\varepsilon\). In fact \(\theta=\omega\zeta\) is primitive of order \(3\cdot2^r\), and \(\Phi_{3\cdot2^r}(X)\) reduces modulo two to \(\Phi_3(X)^{2^{r-1}}\). Substituting \(X=t(1+\varepsilon)\) gives \(\Phi_3(X)=t\varepsilon\), whose square vanishes. The two desired images follow by expressing the two factors as powers of \(\theta\), using the coprime orders three and \(2^r\).

The image of a Weyl numerator at \((a,b)\) is therefore
\[
 \sum_x t^{f(x)-f(x+a)+b\cdot x}
 + \varepsilon\sum_x(\ell(x)+\ell(x+a))t^{f(x)-f(x+a)+b\cdot x}.
\]
Both coefficients must vanish when the complex expectation vanishes. The first is the already checked modulo-two criterion. If it vanishes, the second has two homogeneous binary equations, one for each coefficient in the basis \(1,t\). They are the linear parts of the [signed modulo-four equations](three_logical_sixth_root.md#modulo-four-reductions-of-signed-numerators), with both right-hand sides replaced by zero.

For each symmetric Weyl graph, at least one candidate ray must satisfy both homogeneous equations in order for the graph to be blocked. Affine relabeling of \(f\) also relabels \(\ell\), after subtracting its value at the new origin. Adding a ternary quadratic to \(f\) transports the graph and leaves the dyadic factor intact. The necessary test therefore uses the existing 833 affine phase orbits. The 714 orbits with a modulo-two graph are already excluded.

## Exact counts and dyadic descent

The [bitset sweep](../experiments/logical_dyadic_low_bits.cpp) covers all \(2^{26}\) anchored masks on each of the 119 remaining orbits. Split the mask into two halves of length thirteen. For each ray and each of the four equation values, precompute the bitset of first halves giving those two values. After fixing a second half, the required value for each ray selects one such bitset. A union is taken over the rays of a graph clause and an intersection is taken across graphs. This enumerates every candidate exactly once. The result records the count, a basis of the span, and up to 256 actual candidates for each orbit.

For 54 of the 119 orbits, the only candidate is zero, representing 3,267,216 quadratic phase classes. Suppose a dyadic input in one of these orbits blocked every graph. Its lowest bit would have to vanish after the global gauge choice. Then every \(h(x)\) is even and the same input uses a dyadic root of half the order. Repeat until the clock has order at most two. The [complete sixth-root exclusion](three_logical_sixth_root.md) contradicts blocking at that order. This proves exclusion for every dyadic order on those 54 orbits, in addition to the 714 already covered.

The other 65 orbits have nonzero candidates. Of all 119 candidate sets, 90 are binary linear spaces, as witnessed by equality of their cardinality and the size of their recorded span. In 113 orbits the complete candidate list fits in the artifact. The remaining six include two linear spaces of dimension eighteen. Across the ternary quotient, after weighting by affine orbit size, 72,485,010 nonzero mask and phase-class pairs survive among \(3^{17}(2^{26}-1)\) possibilities. A surviving mask is only a necessary-condition candidate. Its higher bits and complex Weyl expectations remain to be checked.

The [independent replay](../experiments/verify_logical_dyadic_low_bits.py) regenerates the binary equations by single-coordinate flips and swaps the two thirteen-bit halves. It reproduces the count and span for each orbit, checks every stored candidate, and compares each complete small list as a set. [Certificate](../experiments/r05g-logical-dyadic-low-bits.output.jsonl) · [Experiment and replay log](../results/experiments.jsonl)

    g++ -O3 -std=c++20 -Wall -Wextra -Werror \
      experiments/logical_dyadic_low_bits.cpp -o /tmp/ame-logical-dyadic-low-bits
    python -B -S experiments/verify_logical_dyadic_low_bits.py \
      experiments/r05e-logical-prime-power-phases.output.json \
      experiments/r05g-logical-dyadic-low-bits.output.jsonl \
      /tmp/ame-logical-dyadic-low-bits

For each excluded input an all-nonzero logical graph extends by the eight ancilla stabilizers to a maximal physical isotropic subspace. Danielsen's length-eleven classification forces a nonzero label of weight at most five in that space, contradicting maximal mixing. Arbitrary physical local unitaries preserve the exclusion. The general rank-eight and unrestricted AME(11,3) problems remain open. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)
