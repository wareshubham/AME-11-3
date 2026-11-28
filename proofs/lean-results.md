# AME(11,3) Lean results and release status

The eleven-qutrit existence question remains open. This note records the
mathematical scope of the local Lean package and the research items still
under formalization. The combined public release is pending.

## End-to-end statements

| Lean declaration | Statement |
| --- | --- |
| `ame_11_3_support_gap`, `ame_11_3_product_basis_support_gap` | A hypothetical AME(11,3) has 729 or at least 761 nonzero amplitudes, in every orthonormal product basis. |
| `ame_11_3_support_eq_761_binary` | Equality at 761 confines all intermediate probabilities to two allowed symbols on each of six sites. All binary outcomes have nonintegral deficit and the five-site line totals are zero or one. |
| `ame_11_3_product_basis_support_ge_761` | At least 761 amplitudes in every product basis, with the unrestricted ternary Golay uniqueness theorem as an explicit premise. The prior Golay phase exclusion is imported and rechecked. |
| `no_three_diagonal_reductions` | The three specified extensions of a common five-site base cannot all have diagonal six-site reductions in a compatible product basis. The cuts are supplied by permutations. |
| `ame_weyl_expectation_zero` | Every nonidentity physical Pauli of weight at most five has zero expectation in an AME(11,3). |
| `branch_isometry`, `conditionalSchmidtProjector_weyl_zero` | The one-site conditional projector has trace three and satisfies the four-site Pauli erasure identity. |

The 761 proofs use the nonnegative deficit obtained by scaling the probabilities
by 729 and subtracting each positive mass from one. A minimal nonintegral
marginal has two nonintegral points in every occupied coordinate line.
Successive projections double the outcome count, and each projected line
carries at least one unit of deficit. At total deficit 32 the same counting
argument bounds the number of symbols used on every selected site.
[Counting proof](fractional-support-gap.md) · [Equality analysis](conditional-support-audit.md)

## Exact certificates and proof components

| Lean declaration | Scope |
| --- | --- |
| `groupedBranchRelaxation_exists` | The recorded rational coefficients satisfy the weight-grouped Gram relaxation and all 891 complementary contractions. A changed trace coefficient fails. |
| `elevenQutritSwapProbabilities`, `ThreeCopy.groupedCuts_have_verified_minors` | Exact two-copy swap probabilities and inverse minors for all required smaller cuts of the five recorded three-copy graphs. |
| `RankEight.certificate_valid`, `RankEight.no_solution` | The real linear dephasing systems for the eleven recorded graph subcodes are inconsistent. For each nonzero dual column the kernel checks an explicit low-weight physical representative. A changed representative fails. |
| `missing_syndrome_has_weight_five_annihilator` | The one-site symplectic extension argument, using the exact length-eleven distance classification as a premise. |
| `conditional_pair_weight_bound` | Pair-weight bound from the two basis-level observations and the distance classification. |
| `six_le_support_of_pair_bound`, `nine_le_support_of_third_bound`, `seven_le_support_of_orthogonal_shifts` | Consequences for the support of a rank-three projection, with the required basis-level hypotheses explicit. |
| `primePower_phaseSum_nonzero`, `odd_coefficient_aeval_nonzero` | The two cyclotomic nonvanishing arguments used by the affine phase exclusions. |
| `rankNine_purity_contradiction` | The final numerical contradiction with logical purity, conditional on the subgroup bound and ten small directions. |

The rank-eight theorem checks the linear obstruction. Applying it to
arbitrary physical states in the stated eigenspaces also requires the
logical-purity and dephasing derivation. The grouped witness certifies its
stated relaxation. It supplies no eleven-qutrit state.

## Items still open or pending formalization

- `ExistsAMEWithSupport761` and `LabeledConditionalBranchesFeasible` are open propositions in the package.
- The 761 equality result checks the full binary box and each line total. A single Lean formula for the alternating parity description remains to be assembled.
- Rank nine still needs the kernel-checked 198-vertex enumeration and its completeness proof, the logical Pauli derivation, and the physical sector overlap theorem.
- The full physical applications of the conditional stabilizer bounds, the common-basis six-term bound, the two-stabilizer overlap bound, and the phase-family exclusions still need their remaining proof steps.
- The unrestricted complex border-rank bound of 244 still needs the limit and tangent argument in Lean.
- The three-copy inverse minors need the graph-state-to-swap-moment derivation in Lean.

The unchanged Python checks reproduced the atom bound, grouped rational
coefficients, Golay ranks, eleven rank-eight augmented ranks, and the 198
vertices of the rank-nine purity calculation. All eight evaluator tests
passed.

[Lean build and axiom audit](../lean/README.md) · [Priority and attribution](../literature/lean-results-priority.md)
