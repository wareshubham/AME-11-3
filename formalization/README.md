# Lean formalization of the AME(11,3) support obstruction

This project uses Lean 4.19.0 and mathlib v4.19.0. Run these commands from this directory.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get  # optional precompiled mathlib modules
lake build
```

A source build with `lake build` is also possible when the mathlib cache is unavailable.

`IsAME` represents a pure-state coefficient array and defines its subsystem marginal entries by a finite sum over the complementary outcomes. It requires maximally mixed marginals on at most five sites. The empty subsystem condition includes normalization.

- `ame_probability_le` bounds every squared coefficient by `1/729`.
- `three_completions` and `ame_support_size` give the completion bound and the support gap. `boundary_row_card` gives the exact count at 729.
- `probability_eq_of_support_card`, `support_minimum_distance`, and `exists_distance_five` give the code parameters at equality. `golay_support_of_uniqueness` takes the classical Golay uniqueness theorem as an explicit hypothesis.
- `no_ame_nonnegative_up_to_phase` excludes nonnegative amplitudes up to a common phase.
- `flat_five_cut_iff` characterizes a five-site marginal by the three-term phase equations for an affine-closed support with three entries per row. `no_ame_real_boundary_of_uniqueness` excludes real amplitudes at 729 given Golay uniqueness and affine closure of the reference code.

- `Ame11_3.CodewordStabilized` checks the ternary affine-line replacement of three eigencharacter labels. The [purification obstruction](../proofs/codeword_stabilized_purification.md) connects those label conditions to Pauli compressions.

- `Ame11_3.TwoQutritWeyl` verifies that ten projective Weyl directions cannot meet all the two-qutrit commuting planes and checks an explicit eleven-direction cover. The [encoding proof](../proofs/two_logical_qutrits.md) connects this finite calculation to eleven-qutrit marginals.

- `Ame11_3.WeylZeroPatterns` verifies a rational witness for the linear Weyl identities and the real norm inequality that bounds each measurement outcome by one half under a covering zero set. The quantum derivation is in the [zero-pattern proof](../proofs/weyl_zero_patterns.md).

- `Ame11_3.JointWeylCaps` verifies the joint probability bounds, a witness for the individual cap, and the nonnegative row-combination argument for a certificate leaf. The [full exclusion](../proofs/two_logical_qutrits_joint_caps.md) uses a separately verified exact branch certificate.

- `Ame11_3.ThreeLogicalWeyl` verifies the weighted counting and three-point Fourier inversion steps for the [three-logical-qutrit constraints](../proofs/three_logical_qutrits.md). It also verifies the perpendicular count and conditional quotient implications used in the [anchored graph sweep](../proofs/physical_three_logical_encoders.md). The linear witness and graph sweep are checked by standalone exact verifiers.

- `Ame11_3.FourCopyPairMoments` checks the exact two-copy swap probabilities, normalization, parity, and five-site marginal summation used by the [four-copy independent-pair model](../proofs/four_copy_pair_moments.md).

- `Ame11_3.FourCopyPairOverlaps` verifies the finite overlap matrix positivity, Hilbert–Schmidt distance inequalities, the quadratic steps in the exact Schur-complement check, and the linearity and trace-one lower bound used in the [Gram cuts](../proofs/four_copy_gram_cuts.md), along with kernel elimination and the four-standard projection equality used in the [full Gram analysis](../proofs/four_copy_full_gram_sdp.md). It also verifies the implications of a zero Hilbert–Schmidt norm and of the eigenvalue variance bound used in the [compressed-effect calculation](../proofs/four_copy_profile_effects.md).

The classical Golay uniqueness and stabilizer classification are external results. The [Golay phase exclusion](../proofs/golay_phases.md) uses an exact integer certificate and an argument about the component group that remain outside the Lean project. The unrestricted AME(11,3) existence question remains open.
