# Complete sixth-root Weyl exclusion for three logical qutrits

**Theorem.** For a normalized, full-support, equal-magnitude logical input on three qutrits whose relative phases are sixth roots of unity, every eleven-qutrit Clifford encoder with eight fixed stabilizer ancillas has a five-site marginal with
\[
 243\operatorname{Tr}(\rho_A^2)-1\ge 2/729.
\]
The result includes arbitrary physical local unitaries. The finite proof uses the [ternary orbit enumeration](three_logical_ternary_phases.md), its [modulo-two witnesses](three_logical_prime_power_phases.md), and the [published stabilizer exclusion](stabilizer.md).

## Modulo-four reductions of signed numerators

Write the amplitude at \(x\in\mathbb F_3^3\) as \(27^{-1/2}(-1)^{s(x)}\omega^{f(x)}\), with \(s(x)\in\mathbb F_2\) and \(f(x)\in\mathbb F_3\). Fix \(s(0)=0\) using global sign. Affine changes and ternary quadratic changes used to choose a representative for \(f\) preserve the arbitrary-sign family, and transport its Weyl graphs. There are 26 free signs after this gauge choice.

For a ray \((a,b)\) with \(a\ne0\), let \(P_j\) be the set of \(x\) with exponent \(f(x)-f(x+a)+b\cdot x=j\), for \(j=0,1,2\). Put \(u=|P_0|-|P_2|\) and \(v=|P_1|-|P_2|\). The unsigned numerator is \(u+v\omega\). Let \(n_j\) count the points of \(P_j\) where \(s(x)+s(x+a)=1\). The signed numerator has coefficients
\[
 u-2(n_0-n_2),\qquad v-2(n_1-n_2).
\]
A zero is possible only if \(u,v\) are even. In that case it implies two binary linear equations
\[
 \begin{aligned}
 \sum_{x\in P_0\cup P_2}(s(x)+s(x+a))&=u/2\pmod 2,\\
 \sum_{x\in P_1\cup P_2}(s(x)+s(x+a))&=v/2\pmod 2.
 \end{aligned}
\]
These are necessary for an exact zero, and the subsequent enumeration uses the exact signed coefficients when these equations leave a sign assignment.

For an equal-magnitude input, all nonidentity diagonal Weyl expectations are zero. The Lagrangians with no such ray are exactly the 729 symmetric graphs from the ternary experiment. A sign assignment can block every graph only if each graph has an exact zero among its modulo-two candidate rays. Viewing each graph as a clause, a clause containing a smaller clause imposes no additional requirement and can be omitted.

## Two finite checks

The modulo-two certificates already cover 714 affine orbits irrespective of signs. On the remaining 119, the [binary affine search](../experiments/logical_sixth_root.py) starts with all 26 sign variables free. It selects a clause and forms one affine child for every candidate ray whose two equations are consistent. Every blocking assignment belongs to at least one of those children. If a clause has no consistent ray, that branch is closed. If each clause has a ray whose congruences are implied, the algorithm enumerates the remaining affine space and checks the exact signed sums. The emitted trees retain the chosen clause and one ray for each distinct affine child. This bounded pass closes 107 orbits. The other 12 reach its registered node limit. [First-pass proof trees](../experiments/r05f-logical-sixth-root.output.jsonl.gz)

For the 12 remaining orbits, the [direct search](../experiments/logical_sixth_root_direct.cpp) takes the first shortest clause. Any blocker must have a zero on some candidate ray of this clause. For each such ray \((a,b)\), partition the 27 points into the nine translation lines along \(a\). On a line there are four relative sign choices after fixing its first sign. The algorithm checks the \(4^9\) choices for which the total Weyl numerator is exactly zero, using integer coefficients in the basis \(1,\omega\). Every zero derivative lifts to \(2^8\) sign assignments with \(s(0)=0\), by flipping all signs on any selection of the other eight lines. The search checks these lifts against all clauses. Choices from different candidate rays can overlap. None of the 70,367,744 visits gives a blocking assignment. All 12 orbits are excluded. [Direct-search result](../experiments/r05f-logical-sixth-root-direct.output.jsonl)

The [independent verifier](../experiments/verify_logical_sixth_root.py) reconstructs the linear conditions by flipping one sign at a time. It uses the opposite pivot order to check every affine child and exact leaf. For the direct search it independently counts the candidate signs by convolving the nine integer line distributions. A separate deterministic replay checks the signed sums on every direct-search candidate and reproduces the result byte for byte.

    g++ -O3 -std=c++20 -Wall -Wextra -Werror \
      experiments/logical_sixth_root_direct.cpp -o /tmp/ame-sixth-root-direct
    python -B -S experiments/logical_sixth_root_direct.py \
      experiments/r05e-logical-prime-power-phases.output.json \
      experiments/r05f-logical-sixth-root.output.jsonl.gz \
      /tmp/ame-sixth-root-direct --output /tmp/ame-sixth-root-direct-replay.jsonl
    python -B -S experiments/verify_logical_sixth_root.py \
      experiments/r05e-logical-prime-power-phases.output.json \
      experiments/r05f-logical-sixth-root.output.jsonl.gz \
      /tmp/ame-sixth-root-direct-replay.jsonl

## From exact Weyl nonzeros to a physical defect

All 833 ternary orbits therefore admit an all-nonzero Weyl graph for every sign pattern. Each nonzero numerator is an Eisenstein integer with squared modulus at least one. After normalization its Weyl modulus is at least \(1/27\). Extend the graph with the eight ancilla stabilizer directions to an eleven-dimensional isotropic space and apply the physical Clifford. The published distance exclusion forces a nonzero Pauli label in this space onto at most five sites. The label and its negative both contribute at least \(1/729\) to the normalized five-site purity defect. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

Higher dyadic phase factors in the 119 former modulo-two exceptions need a separate argument. The general rank-eight Clifford family and unrestricted AME(11,3) remain open. [Experiment and replay log](../results/experiments.jsonl)
