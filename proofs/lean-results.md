# AME(11,3) Lean results and release status

The eleven-qutrit existence question remains open. This note records the
mathematical scope of the Lean package and the research items still
under formalization. The repository includes the existing
Lean 4.19 fractional-support package merged in PR #2, whose GitHub
workflow passed, and the FS-01 and CS-02 manuscripts on main.
CS-02 gives the analytical reduction for odd numbers of qutrits. The
package below proves its eleven-qutrit exclusion. [PR #2](https://github.com/wareshubham/AME-11-3/pull/2) ·
[Manuscripts](https://github.com/wareshubham/AME-11-3/tree/44fe21359c53948aa945528d04fe0624763106eb/publications)

## End-to-end statements

| Lean declaration | Statement |
| --- | --- |
| `ame_11_3_support_gap`, `ame_11_3_product_basis_support_gap` | A hypothetical AME(11,3) has 729 or at least 761 nonzero amplitudes, in every orthonormal product basis. |
| `ame_11_3_support_eq_761_binary`, `ame_11_3_support_eq_761_parity` | Equality at 761 gives a six-site binary box for the intermediate probabilities. The six-site deficit alternates between two complementary values on the box. The five-site line totals are zero or one. |
| `ame_11_3_product_basis_support_ge_761` | At least 761 amplitudes in every product basis, with the unrestricted ternary Golay uniqueness theorem as an explicit premise. The prior Golay phase exclusion is imported and rechecked. |
| `no_three_diagonal_reductions` | The three specified extensions of a common five-site base cannot all have diagonal six-site reductions in a compatible product basis. The cuts are supplied by permutations. |
| `ame_complex_border_rank_ge_244` | A hypothetical AME(11,3) has unrestricted complex border rank at least 244. The approximating factors and coefficients can be arbitrary. |
| `RankEight.no_graph_sector_ame` | The eleven recorded rank-eight graph subcodes exclude an eleven-qutrit AME state from every joint eigenspace. The theorem allows arbitrary eigenvalues for the graph subcode labels. |
| `RankNine.ame_rankNine_sector_mass_lt`, `RankNine.ame_not_mem_rankNine_sector` | Every rank-nine physical Pauli sector receives strictly less than 425/426 of a hypothetical AME state's mass. Danielsen's classification is explicit. The proof builds the logical coordinates, conditions the physical state, and uses the sharp bound for the joint probability table. |
| `ame_weyl_expectation_zero` | Every nonidentity physical Pauli of weight at most five has zero expectation in an AME(11,3). |
| `ame_stabilizer_overlap_le_third` | The squared overlap of a hypothetical AME(11,3) with any unit stabilizer state is at most one third, using Danielsen's classification as an explicit premise. |
| `ame_rankTen_sector_mass_le_two_thirds` | Any rank-ten common eigenspace receives at most two thirds of the probability of a hypothetical AME(11,3), using Danielsen's classification as a premise. |
| `ame_two_stabilizer_span_mass_le` | The span of any two unit eleven-qutrit stabilizer states receives at most 35/36 of the probability of a hypothetical AME(11,3), using Danielsen's classification as a premise. The two states can come from different stabilizer bases. |
| `no_primePower_stabilizer_mask`, `no_antipodal_stabilizer_mask` | Danielsen's classification excludes arbitrary prime-power masks of prime other than three and antipodal root-of-unity masks on an eleven-qutrit stabilizer reference. The kernel verifies the Weyl expectation formula and the flat affine support property. |
| `no_primePower_affine_quadratic_mask`, `no_antipodal_affine_quadratic_mask` | The same exclusions for an affine support with an explicit quadratic phase reference. A form on the support extends to ambient coordinates. |
| `branch_isometry`, `conditionalSchmidtProjector_weyl_zero` | The one-site conditional projector has trace three and satisfies the four-site Pauli erasure identity. |
| `no_stabilizer_in_relabelled_conditionalSchmidt` | The Schmidt space opposite any single qutrit contains no unit ten-qutrit stabilizer state, assuming Danielsen's classification. |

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
| `RankEight.certificate_valid`, `RankEight.no_logical_state` | No normalized pure three-qutrit state can obey the vanishing expectations required by any of the eleven recorded dephasing certificates. The kernel checks the physical representative weights and the connection to the logical equations. A changed representative fails. |
| `missing_syndrome_has_weight_five_annihilator` | The one-site symplectic extension argument, using the exact length-eleven distance classification as a premise. |
| `conditional_pair_weight_bound` | Pair-weight bound from the two basis-level observations and the distance classification. |
| `six_le_support_of_pair_bound`, `nine_le_support_of_third_bound`, `seven_le_support_of_orthogonal_shifts` | Consequences for the support of a rank-three projection, with the required basis-level hypotheses explicit. |
| `primePower_phaseSum_nonzero`, `odd_coefficient_aeval_nonzero` | The two cyclotomic nonvanishing arguments used by the affine phase exclusions. |
| `LogicalLine.purity_le`, `LogicalLine.purity_attained` | The sharp 5/24 purity cap for a real 3×3 table with uniform rows and non-row affine line masses at most one half. The kernel checks that 233 representative certificates under 108 affine symmetries cover all 18,564 choices of six active boundaries. |
| `LogicalLine.nonRowWeight_le`, `LogicalLine.nonRowWeight_eq_fourier`, `ternaryFourier_outcome_deviation` | The near-uniform table rescaling bound, its interpretation as three Fourier weights, and the estimate that yields the row-mass deviation hypothesis. |
| `weyl_cross_parseval`, `weyl_commuting_expectation_sum` | Operator Parseval and dephasing for normalized pure qutrit states, with every physical label counted. |
| `RankNine.ten_le_hitting_set`, `RankNine.no_logical_state` | The commuting-subgroup incidence argument and contradiction for a pure two-qutrit state, given a small direction and the stated cap in each subgroup. |
| `RankNine.dephasing_relaxation_feasible` | An exact witness assigns weight one third to twelve directions. The weights sum to four, satisfy all forty dephasing equations, and vanish on at least one direction in every commuting subgroup. Some subgroup has total weight one, above the quantum cap of 7/16. |
| `limit_mem_range_of_bounded_below` | Operator-norm convergence preserves membership of limiting vectors in the limiting flattening range when the limiting map is bounded below and its range is closed. |

The border-rank proof checks the one-site contraction identity in a
six-site flattening image. A single five-versus-six cut separates all
limiting product rays, because a collision would give a transverse
tangent in that image. The limit products are orthonormal. The arbitrary
product overlap cap rules out a 243-term limit.
[Border-rank derivation](product-border-rank.md)

The rank-eight proof descends the physical dephasing identity to the
centralizing cosets. The syndrome matrices have explicit right inverses
over the ternary field, and Lean checks the weight and coset of each
certificate representative. The grouped witness certifies feasibility of
the stated relaxation. It supplies no eleven-qutrit state.

## Items still open or pending formalization

- `ExistsAMEWithSupport761` and `LabeledConditionalBranchesFeasible` are open propositions in the package.
- The sharper rank-nine count of surviving directions based on maximizing vertices is still pending as a separate theorem.
- The physical applications of the conditional six-, seven-, and nine-ray support bounds and the common-basis six-term bound still need their remaining proof steps.
- The cyclotomic-integer deformations with changed magnitudes or additional amplitudes still need formalization.
- The three-copy inverse minors need the graph-state-to-swap-moment derivation in Lean.

The unchanged Python checks reproduced the atom bound, grouped rational
coefficients, Golay ranks, eleven rank-eight augmented ranks, and the 198
vertices of the rank-nine purity calculation. All eight evaluator tests
passed.

The verifiers for the separately merged work on `main` also passed. The
rank-nine joint-cap verifier checked 19,807 nodes and 14,838 dual leaves.
The factorized three-copy PPT verifier checked 2,016 marginal equations,
303 positive-semidefiniteness blocks, and 1,241 principal minors in exact
arithmetic. [Rank-nine certificate](two_logical_qutrits_joint_caps.md) ·
[Three-copy certificate](three_copy_factorized_sdp.md)

[Lean build and axiom audit](../lean/README.md) · [Priority and attribution](../literature/lean-results-priority.md)
