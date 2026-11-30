# Necessary Weyl constraints for three-logical-qutrit encodings

Let \(\psi\) be a pure state of three logical qutrits, and append eight fixed stabilizer qutrits before an eleven-qutrit Clifford encoder. Represent the logical Weyl labels by the symplectic space \(V=\mathbb F_3^6\). For each of its 364 projective rays write \(t_r=|\langle W_r\rangle|^2\). An isotropic three-dimensional subspace is called Lagrangian and has 13 projective rays.

If all 13 expectations on one logical Lagrangian are nonzero, take that Lagrangian together with the eight ancilla \(Z\) generators. The [Clifford reduction](two_logical_qutrits.md) and Danielsen's classification produce a physical Weyl of weight at most five with nonzero expectation. Thus an AME output would require the logical zero set to meet all 1,120 Lagrangians.

## Any such zero set contains at least 36 rays

For a pure three-qutrit state, Weyl orthogonality and the rank-one identity give
\[
\sum_r t_r=13,\qquad
\sum_{r\perp v} t_r -9t_v=4.
\]
To obtain the second equation, expand \(27\operatorname{Tr}(\rho W_v\rho W_v^\dagger)=27t_v\) in the Weyl basis. The identity contributes \(1\). The terms in each nonzero ray contribute \(2t_r\) when \(r\perp v\) and \(-t_r\) otherwise. In particular every zero ray has total perpendicular weight four.

Suppose the zero set \(Z\) meets all Lagrangians. Fix a ray \(v\notin Z\). Every Lagrangian containing \(v\) is the inverse image of a two-dimensional isotropic subspace of the symplectic quotient \(v^\perp/v\). Each such inverse image contains a zero ray other than \(v\). Thus the projected rays of \(Z\cap v^\perp\) meet all commuting planes of that quotient. The [two-qutrit finite geometry theorem](../formalization/Ame11_3/TwoQutritWeyl.lean) requires at least eleven projected rays. Consequently there are at least eleven zero rays perpendicular to \(v\).

Double count weighted perpendicular pairs \((v,z)\) with \(z\in Z\). This gives
\[
4|Z|=\sum_v t_v\,|\{z\in Z:z\perp v\}|\ \ge\ 11\sum_v t_v=143.
\]
Hence \(|Z|\ge36\). [Lean](../formalization/Ame11_3/ThreeLogicalWeyl.lean) checks the weighted counting implication. The quotient argument connects its premises to the Weyl geometry.

## The linear identities and all virtual one-qutrit purity bounds admit a witness

For each nondegenerate two-dimensional subspace \(U\subset V\), define a weight vector \(f_U\) by assigning \(3/4\) to the four projective rays of \(U\), \(1/4\) to the 40 projective rays of \(U^\perp\), and zero elsewhere. Both summands of \(V=U\oplus U^\perp\) are nondegenerate. The total weight is 13. For a ray in \(U\), the perpendicular weight is \(3/4+40/4\). For a ray in \(U^\perp\), it is \(4(3/4)+13/4\). For a ray with nonzero components in both, it is \(3/4+13/4\). In each case, subtracting nine times its own weight gives four.

The [certificate](../certificates/three_logical_weyl.json) averages four such vectors. The exact arithmetic [verifier](../experiments/three_logical_qutrits.py) checks that the average satisfies all 364 identities and has 208 zero rays. Every Lagrangian contains at most twelve positive rays. The maximum individual weight is \(3/16\), and the maximum total weight on a nondegenerate two-dimensional subspace is \(3/4\).

A nondegenerate two-dimensional subspace is a virtual one-qutrit subsystem after a Clifford change of coordinates. Its reduced purity is \((1+2\sum_{r\in U}t_r)/3\). The certificate therefore satisfies every linear upper bound \(\sum_{r\in U}t_r\le1\) from those subsystem purities. It is a witness for the stated relaxation. Whether a pure state can realize a zero on every Lagrangian remains open.

## Restricted logical inputs and a constraint for the next search

A logical state that factors across any Clifford-equivalent one-qutrit versus two-qutrit decomposition has a complete Lagrangian. A pure one-qutrit factor has a nonzero Weyl ray by Parseval. The [pure two-qutrit theorem](two_logical_qutrits_joint_caps.md) supplies a commuting plane with all four directions nonzero for the second factor. Their direct sum has nonzero Weyl expectations because the factors multiply.

The same physical exclusion holds for every input with at most four nonzero computational amplitudes and arbitrary magnitudes and phases. If the support lies in an affine plane, an affine Clifford maps it to two logical qutrits with the third fixed. Otherwise the four support points are affinely independent. For any pair \(a,b\), put \(d=b-a\). The shift \(d\) occurs on exactly one ordered pair of support points. All Weyls whose shift is \(d\) and whose phase is perpendicular to \(d\) have nonzero expectation. The purely diagonal directions perpendicular to \(d\) see the probabilities on three distinct projected points of \(V_{\rm comp}/\langle d\rangle\), where \(V_{\rm comp}=\mathbb F_3^3\) is the computational label space. Those probabilities are \(p_a+p_b\) and the two remaining individual probabilities. They cannot yield a zero Fourier coefficient unless all three are \(1/3\). This equality cannot hold for every pair, since it would make every individual probability \(1/3\). Choose a pair for which it fails. The isotropic space spanned by shift \(d\) and the two diagonal directions perpendicular to it then has nonzero expectation on every ray.

There is also a necessary condition that uses the full two-qutrit theorem. Fix any logical ray \(v\) and separate the input into the three measurement sectors for \(v\). For each ray of \(v^\perp/v\), its three projective lifts have expectations given by the three-point Fourier transform of the three sector-weighted conditional expectations, up to Weyl phase conventions. If all three lifts vanish, the corresponding expectation vanishes in each occupied conditional pure state. The quotient directions with all three lifts zero therefore cannot meet all commuting planes. Otherwise every occupied two-qutrit conditional state would contradict the pure two-qutrit theorem. The [Lean module](../formalization/Ame11_3/ThreeLogicalWeyl.lean) verifies the three-point Fourier inversion used here.

The physical encoder adds further necessary constraints. If the physical ancilla label space \(S\) has dimension eight and the output is AME, then \(S\) has no nonzero word of weight at most five. For a five-site set \(A\) and its complement \(B\), let \(s_B=\dim(S\cap V_B)\) and let \(D_A\) be the image of \(S^\perp\cap V_A\) in \(S^\perp/S\). The dimension is \(2+s_B\), since \(S\) projects to \(A\) with rank \(8-s_B\) and has trivial intersection with \(V_A\). Every projective ray of \(D_A\) is zero. The [complementary purity identity](two_logical_qutrits.md) gives \(s_B\le1\), and if \(s_B=1\) then all rays of the analogous \(D_B\) are zero as well. These code-dependent zero sets can be tested against the quotient condition. The [anchored graph sweep](physical_three_logical_encoders.md) uses it and the perpendicular-weight inequality to exclude all 9,841 three-dimensional extensions of a fixed syndrome plane.

Unrestricted AME(11,3) remains open.

## Reproduction after branch integration

The plane-free witness checker is now named `experiments/three_logical_qutrits.py` to distinguish it from the independent lifted-weight checker `experiments/three_logical_weyl.py`. Verify the retained certificate with:

```sh
python -S experiments/three_logical_qutrits.py certificates/three_logical_weyl.json --verify
```

Historical experiment records retain their original command paths and source commits.
