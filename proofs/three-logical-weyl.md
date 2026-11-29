# Weyl constraints for three logical qutrits

Consider an eleven-qutrit Clifford encoder acting on a pure three-qutrit input and eight fixed stabilizer ancillas. Equivalently, consider a pure state in a joint eigenspace of eight independent commuting physical Pauli labels. The results also apply after physical local unitaries. This note gives necessary conditions and an exact witness for part of the resulting relaxation. Independent review is pending.

The [fixed-mask follow-up](weyl-fixed-mask.md) strengthens the zero count to 32, quantifies the subsystem purity bound, and excludes pure inputs with all the zeros of the lift below.

## Necessary logical constraints

Write \(V=\mathbb F_3^6\) for the logical symplectic label space and \(t_r=|\langle W_v\rangle|^2\) for a ray \(r=[v]\). The two nonzero labels of a ray have the same squared expectation. A Lagrangian is a three-dimensional maximal isotropic subspace of \(V\). If the physical output is AME, every logical Lagrangian must contain an exact zero ray. Indeed, it extends the eight physical stabilizers to an eleven-dimensional isotropic label space. [Danielsen's classification](stabilizer.md) forces a nonzero physical label of weight at most five in that extension. Its expectation must vanish, and the logical identity has expectation of modulus one. This is the same encoding argument as for [two logical qutrits](two_logical_qutrits.md).

There are 364 logical rays. Each Lagrangian contains 13 rays. Each ray lies in 40 Lagrangians, since the Lagrangians through \(r\) correspond to maximal isotropic planes in the four-dimensional symplectic quotient \(r^\perp/r\). Counting incidences gives 1,120 Lagrangians and requires at least \(1120/40=28\) zeros.

Equality at 28 would require every Lagrangian to contain exactly one zero. Two distinct perpendicular zero rays would span an isotropic plane, which extends to a Lagrangian. Consequently the 28 zeros would be pairwise nonorthogonal. Choose a representative \(v_i\) of each such ray and form the matrix \(M_{ij}=\langle v_i,v_j\rangle^2\) over \(\mathbb F_3\), using the symplectic pairing. It equals \(J-I\), where \(J\) is the all-ones matrix, and has rank 27, since its kernel consists of the constant vectors. Each row evaluates a homogeneous quadratic in six variables at the 28 representatives. There are only 21 degree-two monomials, so \(M\) has rank at most 21. This contradiction gives **at least 29 zero Weyl rays** for any AME output in the family.

In addition, for any nondegenerate symplectic two-plane \(U\subset V\), the logical one-qutrit subsystem associated with it must have purity strictly less than one:

\[
\frac{1+2\sum_{r\in\mathbb P(U)} t_r}{3}<1.
\]

To see this, extend a symplectic basis of \(U\) to one of \(V\) and implement the coordinate change by a Clifford. A pure reduced qutrit would factor the transformed logical input into a pure qutrit and a pure pair. The qutrit has a nonzero Weyl expectation by Parseval, and the pair has an isotropic plane with all four expectations nonzero by the [two-logical-qutrit theorem](two_logical_qutrits_joint_caps.md). Their direct sum is a logical Lagrangian with all expectations nonzero, a contradiction.

## An exact witness for the capped purity equations

For a pure logical state, Weyl Parseval and dephasing give

\[
\sum_r t_r=13,\qquad \sum_{r\perp v}t_r-9t_v=4.
\]

Equivalently, on full labels let \(t(0)=1\) and \(t(v)=t_{[v]}\) for \(v\ne0\). The unnormalized symplectic Fourier transform satisfies \(\mathcal F_V t=27t\). The sum over nonzero label pairs contributes \(2t_r\) on commuting rays and \(-t_r\) elsewhere. At \(v=0\) this identity is exactly Parseval.

Split \(V=A\oplus B\) into symplectic spaces of dimensions four and two. On \(A\), take the previously verified [two-qutrit capped rational weights](../certificates/capped_weyl_zero_patterns.json), extended by \(a(0)=1\). Its purity equations give \(\mathcal F_A a=9a\), and every isotropic plane of \(A\) has a zero ray. On \(B\), set \(b(0)=1\) and \(b(v)=1/4\) for \(v\ne0\). The sum over all characters at a nonzero label is zero, so \(\mathcal F_B b=3b\). Thus \(t(a',b')=a(a')b(b')\) satisfies the three-qutrit Fourier identity and \(0\le t_r\le1/4\) on all nonidentity rays. The quarter cap is an additional constraint tested in this relaxation.

For any Lagrangian \(L\subset V\), the projection to \(A\) contains a two-dimensional isotropic subspace. If the projection has dimension two, its kernel \(L\cap B\) is a line. The \(B\)-components of \(L\) must lie in that same line by isotropy. The projection to \(A\) is then isotropic. Otherwise the projection has dimension three and equals \(u^\perp\) in \(A\), where \(u\) is any nonzero vector of \(L\cap A\). It contains an isotropic plane spanned by \(u\) and any independent vector in \(u^\perp\). In either case, lift a zero ray of \(a\) in the plane to \(L\). The lifted weight is zero. The resulting 180 projective zeros therefore meet all 1,120 Lagrangians.

The \(B\) plane has a weight sum of one and would give a pure reduced qutrit. The witness consequently violates the strict subsystem purity condition above. A bounded check averaged the witness with its image under each of the 728 symplectic transvections \(v\mapsto v+\lambda\langle e,v\rangle e\), for the 364 axis rays \(e\) and \(\lambda\in\{1,2\}\). Each average preserves the purity equations and the quarter cap. Exactly eight averages preserve the zero cover, and all eight still attain purity one on a symplectic two-plane. This exhausts the registered transvection screen. Feasibility under strict subsystem purity and the general rank-eight case remain open.

The [exact checker](../experiments/three_logical_weyl.py) and [recorded output](../experiments/r05c-three-logical-weyl.output.json) use Python's standard library. The checker constructs all Lagrangians by extending isotropic two-planes. A separate calculation used reduced-row-echelon bases and checked the full 729-label Fourier identity.

    python -S experiments/three_logical_weyl.py experiments/r05c-three-logical-weyl.output.json
