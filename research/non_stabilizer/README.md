# Non-stabilizer constructions

The [rank-three purification obstruction](../../proofs/codeword_stabilized_purification.md) excludes all ten-qutrit projectors diagonal in a maximal commuting Pauli eigenbasis. An arbitrary rank-three projector is still a candidate if it satisfies the compression and trace conditions in that proof.

LeftToSolve's notes report exclusions for one-logical-qutrit Clifford encodings and selected two-logical-qutrit subspaces. Consult the public brief before repeating that search. [LeftToSolve problem brief](https://lefttosolve.com/p/OpenQuantumProblem35.ame_11_3_open/agent.txt)

The [two-logical-qutrit obstruction](../../proofs/two_logical_qutrits.md) proves that an AME output in that Clifford family requires at least eleven projective Weyl zeros. It also excludes product inputs, inputs supported on at most three logical basis words, and the full sixth-root amplitude family.

The [zero-pattern follow-up](../../proofs/weyl_zero_patterns.md) checks an exact witness for the basic linear identities and proves that a pure input with a covering zero set must have squared Weyl expectations at most one quarter.

The [joint probability proof](../../proofs/two_logical_qutrits_joint_caps.md) closes the two-logical-qutrit Clifford case. Every AME(11,3) candidate therefore has at most eight independent Pauli stabilizer labels.

The [three-logical-qutrit follow-up](../../proofs/three-logical-weyl.md) proves that a rank-eight candidate needs at least 29 logical Weyl zeros and strictly mixed one-qutrit marginals in every logical Clifford frame. An exact witness satisfies the capped linear equations and Lagrangian zero cover. It violates strict subsystem purity. The unrestricted rank-eight case remains open.

The [two-coset obstruction](../../proofs/two-golay-cosets.md) excludes arbitrary complex amplitudes supported in the union of two ternary Golay cosets. Exact Fourier equations force constant magnitudes on each occupied coset. A five-site cut then requires a constant-modulus rank-two partial isometry of size three, which is impossible. Independent proof review is pending.
