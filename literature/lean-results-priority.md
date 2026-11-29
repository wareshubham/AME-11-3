# Priority audit for the AME(11,3) Lean results

Search dates: 2026-11-28 and 2026-11-29 UTC. The review covers publicly accessible preprints,
papers, repository history, and Lean statements found by searching the
parameters, exact constants, and equivalent coding-theoretic formulations.
Priority claims below refer to the sources inspected. Unindexed work and
private manuscripts could not be checked.

| Candidate | Earliest evidence located for this derivation | Closest earlier results and scope |
| --- | --- | --- |
| Support size is 729 or at least 761 | [34bb362, 2026-11-27](https://github.com/wareshubham/AME-11-3/commit/34bb3624e8bae511ac1b229927b49ca7959c715c) | Mishra proves 729 or at least 735. Literature on integral trades and weighted designs supplies related counting language. The nonnegative real deficit with integral marginals and the explicit 761 bound were absent from the inspected sources. |
| A 761-term state has fractional weights confined to a binary box on six coordinates | Local proof commit `e5b9ab2`, 2026-11-28. PR #1 gives a weaker six-or-seven-coordinate condition. | The classical minimum-volume trade results concern pairs of discrete collections with cancelling incidence counts. The AME result uses fractional real deficits, whose line sums are positive integers. No earlier instance with these hypotheses was located. |
| Conditional Schmidt support and its stabilizer pair-weight inequality | [78f9105](https://github.com/wareshubham/AME-11-3/commit/78f91053f1e943cb764a2860b5f41dff749dba65) excludes stabilizer rays. Local `e5b9ab2` derives the pair inequality and six-, seven-, and nine-ray bounds. | The AME-to-pure-code correspondence and stabilizer lengthening are established. Danielsen supplies the length-eleven minimum-distance ceiling. The inspected sources do not give these specific inequalities for a hypothetical AME(11,3) Schmidt projector. |
| Nine commuting Pauli symmetries excluded and sector probability below 425/426 | [fb9390f](https://github.com/wareshubham/AME-11-3/commit/fb9390f3f2046dcf25c509841fe77f6e730b0419) and [59e3954](https://github.com/wareshubham/AME-11-3/commit/59e39549f3ba6fc82c5b6aff6ef544a50f34ee66) | Danielsen proves the stabilizer classification. The logical two-qutrit argument applies to arbitrary vectors within Pauli sectors. No earlier statement of the 425/426 bound was found. |
| Rank-nine sector probability below 274/275 | `RankNine.ame_rankNine_sector_mass_lt_sharper` | This combines the 425/426 proof with the eleven-direction cover result already formalized on `main`. The checked repository history had no earlier statement of the stronger constant. The follow-up external search could not be completed because the search connector kept requesting authentication. [Earlier cover proof](../formalization/Ame11_3/TwoQutritWeyl.lean) · [Derivation](../proofs/rank-nine-overlap.md) |
| Sharp 5/24 purity cap for the 3×3 logical table | [Rank-nine derivation at 53d8a77](https://github.com/wareshubham/AME-11-3/blob/53d8a77541c9bc0ee262d68aa428c66af920c582/proofs/rank-nine-cosets.md) | A follow-up search for the constant and for row sums 4, line cap 6, and squared norm 30 found related uses of the order-three affine plane in qutrit SIC geometry. The inspected results used different constraints. [Tabia and Appleby](https://arxiv.org/abs/1304.8075) |
| Twelve-direction witness for the rank-nine dephasing relaxation | `RankNine.dephasing_relaxation_feasible` | The twelve directions form a 3-tight set in the symplectic generalized quadrangle W(3,3). Commit `15d0b21` gives an earlier eight-direction witness for the same feasibility claim. The twelve-direction certificate is a different example. [Weyl zero patterns](https://github.com/wareshubham/AME-11-3/blob/15d0b21/proofs/weyl_zero_patterns.md) · [Bamberg, Law and Penttila](http://cage.ugent.be/~bamberg/Research_files/Tight%20sets%20and%20m-ovoids%20of%20finite%20generalised%20quadrangles.pdf) · [Saniga and Planat](https://arxiv.org/abs/quant-ph/0403095) |
| Eleven specific rank-eight joint eigenspaces excluded | [9fac77c](https://github.com/wareshubham/AME-11-3/commit/9fac77cc111c069656ba8d5f715041856222ac62) | Quantum enumerator identities and Pauli dephasing supply the background. The certificate concerns the listed graph subcodes and every syndrome sector for those subcodes. |
| At least six terms in a common eleven-site stabilizer basis and at most 35/36 mass in any two-stabilizer span | [7599062](https://github.com/wareshubham/AME-11-3/commit/759906202937ce3218745a5c81f0116377f88e82) and [57577fd](https://github.com/wareshubham/AME-11-3/commit/57577fdd5643b4c273ecb4273cd7890f86f630f2) | The Pauli weights and overlap law for stabilizer states are established ingredients. The searched sources did not give those AME(11,3) constants. The six-term result uses a single shared eigenbasis. |
| Product border rank at least 244 | [516f6ec](https://github.com/wareshubham/AME-11-3/commit/516f6ecd38d09c735bbeba85a412143af1901aae) | The rank-243 flattening bound follows from the five-site dimension. The claimed increment uses a limit of arbitrary product decompositions and tangent directions in the six-site images. Product-basis support and tensor-network bond bounds concern different invariants. |
| At most two diagonal six-site reductions extending the same five sites in a compatible product basis | [83ac3aa](https://github.com/wareshubham/AME-11-3/commit/83ac3aa4b0a5330bc1869daafc2f0001fb212ab2) | The proof reduces the compatibility condition to the established dimension obstruction for a strength-two orthogonal array on nine rows. Priority is scoped to the compatibility statement. |
| Antipodal, prime-power, and congruence phase exclusions | [fcaaf59](https://github.com/wareshubham/AME-11-3/commit/fcaaf59a2be03f76ddf0df79296f0b4227158c70) and [4ffa661](https://github.com/wareshubham/AME-11-3/commit/4ffa661ba259714470744120462d0fa556f4b615) | The quadratic-phase stabilizer correspondence and the cyclotomic obstruction to vanishing prime-power sums are established. The scoped AME exclusions combine these facts with the low-weight stabilizer classification. |
| Rational witness for the three-branch grouped relaxation | [53d8a77](https://github.com/wareshubham/AME-11-3/commit/53d8a77541c9bc0ee262d68aa428c66af920c582) | Earlier shadow and weight-enumerator work gives purity constraints. No same nine-index-pair rational witness was located. Its theorem is finite feasibility of the grouped constraints. |

## Sources inspected

- Ansh Mishra, *Eleven-qutrit perfect tensors must spread beyond the Golay code*, October 2026. The amplitude bound, the weaker support dichotomy, and arbitrary-phase exclusion on Golay support are prior formal results. [Pinned Lean targets](https://github.com/anshM123/AME-11-3/blob/ae6b47252c971a08b00f907541316b7dc4959622/lean/AME113/FormalTarget.lean)
- Lars Eirik Danielsen, *On the Classification of Hermitian Self-Dual Additive Codes over GF(9)*, Section VI. The length-eleven classification rules out distance six for the indicated additive self-dual codes. [arXiv:1106.2428](https://arxiv.org/abs/1106.2428)
- Philippe Delsarte and Jean-Marie Goethals, *Unrestricted codes with the Golay parameters are unique*, 1975. The perfect-code uniqueness premise concerns unrestricted codes and Hamming equivalence. [DOI](https://doi.org/10.1016/0012-365X(75)90047-3)
- Denis S. Krotov, *On the gaps of the spectrum of volumes of trades*. The volume is a count of discrete blocks rather than a real deficit. [arXiv:1811.00015](https://arxiv.org/abs/1811.00015)
- Ramadas et al., *Minimal decomposition entropy and optimal representations of absolutely maximally entangled states*. The product-basis support result gives the general flattening lower bound. [arXiv:2512.02749v2](https://arxiv.org/html/2512.02749v2)
- Huber and Grassl, *Quantum Codes of Maximal Distance and Highly Entangled Subspaces*. AME and pure-code correspondence and highly entangled subspaces. [Quantum 4, 284](https://doi.org/10.22331/q-2020-06-18-284)
- Huber et al., *Bounds on absolutely maximally entangled states from shadow inequalities, and the quantum MacWilliams identity*. The two-copy transform is established and serves as background for the repository's exact data. [arXiv:1708.06298](https://arxiv.org/abs/1708.06298)
- *Tensor network decompositions for absolutely maximally entangled states*. Tensor-network decompositions are distinct from membership in the closure of sums of 243 product tensors. [Quantum 8, 1339](https://doi.org/10.22331/q-2024-05-08-1339)

The repository's generalized fractional-support proof was merged in
PR #2 on November 29. Its Lean 4.19 workflow passed. This is repository
prior work for the 729-or-761 implication, and the Lean 4.33 package
also checks the eigenspace and equality results described above.
[PR #2](https://github.com/wareshubham/AME-11-3/pull/2) ·
[Successful Lean workflow](https://github.com/wareshubham/AME-11-3/actions/runs/46244984838)

The newly merged GitHub work proves the exact two-logical-qutrit
exclusion using a finite branching certificate. Its Lean 4.19 package
checks the row inequality, the counting obstruction, and the certificate
leaf implication. The Python verifier separately checked 19,807 reachable
nodes and 14,838 integer dual certificates. The earlier rank-nine
derivation above uses the sharp 5/24 bound and also addresses positive
leakage from the sector. [Merged work](https://github.com/wareshubham/AME-11-3/commit/83de175) ·
[Joint-cap certificate](https://github.com/wareshubham/AME-11-3/blob/c50eb42/proofs/two_logical_qutrits_joint_caps.md)

The broad searches also checked the AME survey, the open-problem listing,
the Error Correction Zoo's perfect-tensor entry, the Formal Conjectures
statements, and recent preprints
on code stability, graph-state rank and purity, and mixed-dimension
AME constructions. Public and local commit dates are recorded separately
because a local timestamp alone does not establish public priority.
[AME survey](https://arxiv.org/abs/2508.04777) ·
[Open Quantum Problem 35](https://oqp.iqoqi.oeaw.ac.at/existence-of-absolutely-maximally-entangled-pure-states)
