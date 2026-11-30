# Affine reduction of the remaining twelfth-root cases

Twelfth-root phases are excluded in 831 of the 833 ternary phase orbits for equal-magnitude three-logical-qutrit inputs to Clifford encoders with eight stabilizer ancillas. The remaining two ternary orbits reduce to a single low-bit mask and its conjugate. This is an exclusion within the stated phase and encoder family. [Prior next-bit exclusions](three_logical_dyadic_second_bits.md) · [Exact certificates](../experiments/r05j-logical-twelfth-root-orbits.output.jsonl.gz)

## Affine symmetries of the low bits

Write an anchored logical input as $27^{-1/2}\omega^{f(x)}i^{h(x)}$ on $\mathbb F_3^3$, with $h(0)=0$ and low bit $\ell=h\bmod2$. For an affine bijection $g$ such that $f\circ g-f$ is a ternary quadratic, pull back the input by $g$, multiply pointwise by $\omega^{f(x)-f(gx)}$, and remove the common factor $i^{h(g0)}$. The resulting input has the same ternary phase function $f$ and exponent $h'(x)=h(gx)-h(g0)\pmod4$. In particular the low bit becomes $\ell'(x)=\ell(gx)+\ell(g0)\pmod2$. The transformation and its inverse give a bijection between all lifts of the two low masks.

The affine pullback and the quadratic multiplier act as Clifford operations preserving the diagonal logical Weyl Lagrangian. They therefore permute the 729 Lagrangians transverse to it, namely the symmetric Weyl graphs. Individual expectations can pick up a unit factor, and reversing a ray replaces an expectation by its conjugate up to a unit factor. Exact zeros are preserved under this transport. The first-order zero test is preserved as well. In the characteristic-two ring of that test, conjugation sends $t$ to $t^2$ and $1+\varepsilon$ to its inverse $1+\varepsilon$. Unit factors stay invertible. Thus a single representative need be tested for each orbit of low masks under these affine symmetries. [First-order proof](three_logical_dyadic_low_bits.md)

## Exact orbit coverage and results

The registered search covered the six phase orbits omitted from the earlier order-four test because their low-mask lists were truncated. It reconstructed complete low-mask sets with a split-bitset sweep, or by enumerating the archived span when its cardinality matched the independently verified count. It obtained affine stabilizer generators by tracing the ternary phase orbit under the four affine generators and recording the stabilizer elements from returning paths. It then applied the four next-bit equations and exact integer-sign checks to each low-mask orbit representative.

| Ternary representative | Nonzero low masks | Affine mask orbits | Excluded mask orbits |
| --- | ---: | ---: | ---: |
| 112 | 587 | 24 | 23 |
| 224 | 587 | 24 | 23 |
| 837 | 262,143 | 215 | 215 |
| 1674 | 262,143 | 215 | 215 |
| 2614 | 376 | 36 | 36 |
| 2860 | 376 | 36 | 36 |
| **Total** | **526,212** | **550** | **548** |

The independent verifier checks that each permutation is affine and preserves $f$ modulo quadratics by elimination over $\mathbb F_3$. It constructs the subgroup and each mask orbit by direct action. It verifies the first-order equations for each representative and checks that the disjoint orbit sizes, with the zero mask added, match the earlier exact count. Applying a verified subgroup is enough for this argument. The verifier then rebuilds the exact Weyl polynomials and replays all 548 exclusion trees. The zero mask uses only sixth-root phases and is covered by the earlier complete exclusion. [Independent verifier](../experiments/verify_logical_twelfth_root_orbits.py) · [Sixth-root proof](three_logical_sixth_root.md) · [Registered run](../experiments/r05j-logical-twelfth-root-orbits.manifest.json)

Both bounded cases used the same singleton mask, decimal 64444254. It assigns low bit one when $x_1+x_2+x_3\ne0$ in $\mathbb F_3$ and zero otherwise. Both exact searches reached the registered node limit. Representatives 112 and 224 are ternary negatives of one another, digit by digit. Complex conjugating $i^{\ell+2s}$ retains $\ell$ and sends $s$ to $s+\ell$ modulo two. It also transports graph $b=Aa$ to graph $b=-Aa$. Thus the two open cases are equivalent as full exact sign problems. The certificates leave the existence of a blocker for this mask unresolved.

Any complete nonzero logical Weyl graph extends with the ancilla stabilizers to a maximal physical isotropic subspace. The length-eleven distance classification then forces a nonzero label of weight at most five, excluding a maximally mixed five-site reduction. This argument also covers physical local-unitary equivalents of the scoped encoder states. General rank-eight encodings and unrestricted AME(11,3) remain open. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

    python -B -S experiments/verify_logical_twelfth_root_orbits.py \
      experiments/r05g-logical-dyadic-low-bits.output.jsonl \
      experiments/r05j-logical-twelfth-root-orbits.output.jsonl.gz
