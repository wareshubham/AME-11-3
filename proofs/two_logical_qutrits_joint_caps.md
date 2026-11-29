# Exclusion of all two-logical-qutrit Clifford encodings

**Theorem.** Every pure two-qutrit state has a two-dimensional isotropic Weyl label space whose four projective expectations are all nonzero. Consequently an eleven-qutrit Clifford encoder acting on an arbitrary pure two-qutrit input and nine stabilizer ancillas cannot prepare an AME(11,3) state. The physical consequence uses [Danielsen's stabilizer distance classification](stabilizer.md) through the [encoding reduction](two_logical_qutrits.md).

The logical theorem uses the joint probability bounds below and an exhaustive certificate checked by integer arithmetic. The [Lean module](../formalization/Ame11_3/JointWeylCaps.lean) formalizes the probability concentration bound and the real-arithmetic rule for the certificate leaves. The full instance enumeration is checked by the standalone Python verifier.

## Joint probabilities on a commuting plane

Suppose the exact Weyl zeros of a pure two-qutrit state meet every commuting plane. Write \(t_r=|\langle W_r\rangle|^2\). The [prior probability argument](weyl_zero_patterns.md) gives \(0\le t_r\le1/4\) and bounds every eigenvalue outcome of a nonidentity Weyl by \(1/2\). We sharpen the constraints by using a joint measurement of the two commuting generators of a plane \(L\).

The joint eigenbasis is indexed by the nine characters of the commuting group. Each character occurs once because the identity is the only group element with nonzero trace. Its outcome probabilities \(p_b\) form a probability distribution on the affine plane \(\mathbb F_3^2\). An outcome of an individual Weyl in \(L\) is the sum over one affine line in a parallel class. A zero expectation makes its three outcome probabilities all \(1/3\).

Fix a joint outcome \(b\). The four lines through \(b\) contain it four times and every other point once, so their probabilities add to \(1+3p_b\). If at least \(k\) of the four projective directions are zero, those \(k\) lines each have mass \(1/3\) and the remaining lines each have mass at most \(1/2\). Thus
\[
p_b\le \frac13-\frac{k}{18}.
\]
Choose one zero direction and use its lines as rows. Each row has mass \(s=1/3\). A nonnegative row of mass \(s\) with entries capped by \(m\ge s/2\) has squared mass at most \(m^2+(s-m)^2\). If its largest entry is \(a\le s/2\), the squared mass is at most \(as\le s^2/2\). Otherwise the other entries contribute at most \((s-a)^2\) and \(a^2+(s-a)^2\) is increasing on \([s/2,m]\). The three rows together give
\[
\sum_b p_b^2\le 3\bigl(m^2+(1/3-m)^2\bigr).
\]
Character orthogonality gives \(9\sum_b p_b^2=1+2\sum_{r\in L}t_r\). For \(k=1\), \(m=5/18\) gives \(\sum_{r\in L}t_r\le7/12\). For \(k\ge2\), using \(m=2/9\) gives \(\sum_{r\in L}t_r\le1/3\).

The individual cap alone is insufficient. The [rational witness](../certificates/capped_weyl_zero_patterns.json) has 20 zero rays meeting every plane and satisfies the pure-state linear identities with weights in \(\{0,1/8,1/4\}\). The Lean module also checks this witness.

## Exhaustive contradiction

Scale by \(x_r=12t_r\). The certificate uses these necessary conditions:

- \(x_r\ge0\) and \(x_r\le3\) for each ray.
- \(\sum_{r\perp v}x_r-3x_v=12\) for each ray \(v\), encoded as two inequalities.
- \(\sum_{r\in L}x_r\le7\) for every commuting plane. Once a branch specifies two zero rays in \(L\), the bound tightens to \(4\).
- Every commuting plane contains at least one zero.

A set meeting every plane needs at least eleven rays by the [finite Lean result](../formalization/Ame11_3/TwoQutritWeyl.lean). Each ray belongs to four planes. There are only 40 planes, so some plane has two distinct zero rays. The symplectic group is transitive on ordered pairs of independent commuting rays. To see this, use their two representatives as a basis for their isotropic plane and extend it to a symplectic basis. Therefore the exact branching starts with rays \(0,1\) prescribed zero in the canonical order, since their labels are independent and commute. This coordinate change preserves every equation and plane condition above.

At an internal node, a plane disjoint from the prescribed zeros is selected and the four children prescribe each one of its rays as an additional zero. Any putative solution follows at least one child. At a leaf, the certificate specifies a nonnegative integer multiplier for each utilized row of the inequalities. The weighted sum has nonnegative coefficients on every ray outside the prescribed zeros, and a strictly negative right side. Because the other rays vanish and all coordinates are nonnegative, this is a contradiction. This verifies every terminal case over the reals.

The [compressed certificate](../certificates/weyl_joint_cap_infeasible.json.gz) has **19,807** reachable nodes, including **14,838** exact infeasibility leaves. The [verifier](../experiments/weyl_joint_cap_certificate.py) reconstructs the ray and plane geometry, checks that every branch covers all four possibilities, and checks every row combination with Python integers. It needs only the standard library in verification mode.

```sh
python -S experiments/weyl_joint_cap_certificate.py \
  certificates/weyl_joint_cap_infeasible.json.gz --verify
```

The logical theorem follows. Equivalently, an AME(11,3) state can have at most eight independent Pauli stabilizer labels. Nine such labels commute and can be mapped by a Clifford to nine ancilla \(Z\) operators, with their eigenvalues absorbed by local shifts. The normalized common eigenstate is then a pure two-qutrit input with nine fixed ancillas. Local unitaries preserve the AME condition, so the exclusion also applies to the local-unitary orbits of these Clifford outputs. Unrestricted AME(11,3) remains open.
