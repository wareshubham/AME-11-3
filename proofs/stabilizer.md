# Stabilizer AME(11,3) exclusion

**Theorem.** An eleven-qutrit Pauli stabilizer state cannot have all five-site marginals maximally mixed. The same holds for every state locally unitarily equivalent to a Pauli stabilizer state.

Let `S` be the stabilizer of a putative state. Removing scalar phases identifies `S` with an 11-dimensional additive subspace `C` of the 22-dimensional ternary Pauli label space. Pauli commutation is the symplectic form on this space, so `C` is isotropic and equals its symplectic dual by dimension. On each site, a nonzero Pauli label is precisely a nonidentity Pauli up to phase. Identifying the two ternary labels on each site with an element of GF(9) identifies the commutation form, up to a fixed nonzero scalar, with the trace-Hermitian form. Thus `C` is a trace-Hermitian self-dual additive GF(9) code, and Hamming weight in `C` equals Pauli support size. [Danielsen, Sections I–II](https://arxiv.org/pdf/1106.2428)

Every nonidentity stabilizer element has expectation 1. If such an element had support size at most five, its expectation would be zero, because it is traceless on any five-site subsystem containing its support and that subsystem has density matrix `I/243`. Consequently `C` would have minimum distance at least 6.

The self-dual additive Singleton bound gives distance at most 6 at length 11. Danielsen's classification excludes parameters `(11, 3^11, 6)`, so no such stabilizer exists. Local unitaries conjugate subsystem marginals and preserve maximal mixing. [Danielsen, Sections I and VI](https://arxiv.org/pdf/1106.2428#page=7)

Review status is pending. The proof uses the published computer classification.
