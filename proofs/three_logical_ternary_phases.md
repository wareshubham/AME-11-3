# Exhaustive Weyl exclusion for ternary phases on three logical qutrits

**Theorem.** Take an arbitrary function \(f:\mathbb F_3^3\to\mathbb F_3\) and the normalized logical state
\[
 |f\rangle=27^{-1/2}\sum_{x\in\mathbb F_3^3}\omega^{f(x)}|x\rangle,
 \qquad \omega=e^{2\pi i/3}.
\]
Every eleven-qutrit Clifford encoding of this state with eight fixed stabilizer ancillas has some five-site marginal \(\rho_A\) with
\[
 243\operatorname{Tr}(\rho_A^2)-1\ge 2/81.
\]
The same bound holds after arbitrary physical local unitaries. The proof uses an exact finite enumeration and the [published stabilizer distance exclusion](stabilizer.md).

## Weyl expectations and allowed reductions

For \(X^aZ^b\), with \(a,b\in\mathbb F_3^3\), the numerator of its expectation is
\[
 W_f(a,b)=\sum_x\omega^{f(x)-f(x+a)+b\cdot x}.
\]
If \(a=0\) and \(b\ne0\), the numerator vanishes. Every Lagrangian disjoint from the diagonal Weyl label space is the graph \(b=Aa\) for a symmetric \(3\times3\) matrix over \(\mathbb F_3\). Indeed, projection onto the translation component is then an isomorphism, and isotropy is equivalent to symmetry of the graph map. There are \(3^6=729\) such graphs. Checking the thirteen projective translation rays suffices because the two nonzero labels on a ray have conjugate Weyl expectations up to phase.

Adding a quadratic \(q(x)=c+\ell\cdot x+x^TGx/2\) changes \(W_f(a,b)\), up to scalar phase, to \(W_f(a,b-Ga)\), where \(G\) is symmetric. Precomposing by an invertible affine map \(x\mapsto Mx+s\) replaces the labels by \((Ma,M^{-T}b)\), again up to phase. Both operations preserve the existence of a graph with all nonzero expectations and preserve the minimum modulus of its nonidentity expectations.

Quadratic evaluations are determined by their values at \(0,e_i,2e_i\), and \(e_i+e_j\) for \(i<j\). The first seven values recover the constant, linear and square terms. The other three recover the mixed terms. Subtracting this quadratic makes these ten values zero. This gives exactly one representative per quadratic coset, with seventeen free ternary values.

## Exact enumeration

The [C++ experiment](../experiments/three_logical_ternary_phases.cpp) associates each quotient point to its base-three index in \([0,3^{17})\). It visits each index once in a global bitset. Starting with the first unvisited index, it traverses its quotient orbit using a cyclic coordinate permutation, the shear \(x_1\mapsto x_1+x_2\), the sign reversal \(x_1\mapsto-x_1\), and the translation \(x_1\mapsto x_1+1\). Their action is the pointwise affine pullback followed by quadratic normalization.

These operations generate the affine group. Cyclic conjugates of the shear and their commutators give all elementary shears. They generate \(\mathrm{SL}(3,3)\), and the sign reversal supplies the other determinant. Conjugating the translation gives the three coordinate translations. The orbit computation uses packed ternary values, with the linear action precomputed on short coordinate groups. These tables are obtained by applying the same affine and quadratic-normalization formulas to each basis value and adding their images modulo three.

For each orbit representative the experiment counts the three root-of-unity exponents for all \((a,b)\) with \(a\) one of the thirteen directions. If the counts are \(c_0,c_1,c_2\), the squared numerator is \(u^2-uv+v^2\), with \(u=c_0-c_2\), \(v=c_1-c_2\). The checker tests the graph matrices in base-three order and records the first matrix with no zero numerator. Once divided by \(27^2\), every recorded minimum of the squared numerator is at least \(9/27^2=1/81\).

The complete run covers all 129,140,163 quotient points in 833 orbits. Each orbit has a graph certificate. The [independent Python replay](../experiments/verify_logical_ternary_phase_orbits.py) evaluates all 833 graph witnesses directly and checks the orbit count by Burnside's lemma. It enumerates all 303,264 affine maps in 35 conjugacy classes. For a point permutation \(P\) and the matrix \(Q\) of ten quadratic evaluation columns, the rank of \([P-I\mid Q]\) gives fixed-space dimension \(27-\operatorname{rank}_{\mathbb F_3}([P-I\mid Q])\) in the quotient. The resulting Burnside count is 833. The registered C++ traversal establishes distinct orbit coverage. [Complete orbit certificates](../experiments/r05d-logical-ternary-phase-orbits.output.jsonl) · [Experiment and replay log](../results/experiments.jsonl)

    g++ -O3 -std=c++20 -Wall -Wextra -Werror \
      experiments/three_logical_ternary_phases.cpp -o /tmp/ame-ternary-phase-orbits
    /tmp/ame-ternary-phase-orbits /tmp/ame-ternary-phase-replay.jsonl
    python -B -S experiments/verify_logical_ternary_phase_orbits.py \
      /tmp/ame-ternary-phase-replay.jsonl

## Physical consequence and stability

Before encoding, adjoining the eight ancilla stabilizer directions to a certified logical graph gives an eleven-dimensional isotropic Pauli label space. Every nonidentity label in it has expectation of modulus at least \(1/9\) in the product of the logical input and ancillas. A physical Clifford preserves these magnitudes. Danielsen's length-eleven classification forces a nonzero label of weight at most five in the resulting maximal isotropic space. A five-site set containing that label also contains its negative, with the same expectation modulus. By qutrit Weyl Parseval the normalized marginal defect is at least \(2(1/9)^2=2/81\). Local unitaries preserve marginal purities. [Danielsen, Section VI](https://arxiv.org/pdf/1106.2428#page=7)

More generally, if another normalized pure logical input is within trace norm \(\tau<1/9\) of the density matrix of one of these states, the same argument gives defect at least \(2(1/9-\tau)^2\). Each unitary Weyl expectation changes by at most \(\tau\). A logical Clifford image of a certified input has the same guarantee because it transports its Lagrangian.

An input supported on a proper affine logical subspace can be mapped by a logical Clifford to a state on at most two logical qutrits with additional stabilizer ancillas. Such encodings are covered by the [two-logical-qutrit exclusion](two_logical_qutrits_joint_caps.md). The full-support enumeration here applies to arbitrary ternary phases and equal magnitudes. The general three-logical-qutrit and unrestricted AME(11,3) problems remain open.
