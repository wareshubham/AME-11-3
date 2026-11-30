# A logical purity gap and a fixed Weyl zero-pattern exclusion

Let \(V=\mathbb F_3^6\) be the Weyl label space of three logical qutrits. The [rank-eight reduction](three-logical-weyl.md) requires the zero expectations of an AME candidate to meet every Lagrangian, meaning every three-dimensional maximal isotropic subspace of \(V\). We strengthen the zero-ray count, give a quantitative subsystem purity bound, and exclude the zero pattern of the previous tensor-lift witness. The general rank-eight and unrestricted AME problems remain open.

## At least 32 zero rays

Let \(B\) be a set of rays meeting every Lagrangian. Put \(m=|B|\), and let \(e\) count unordered perpendicular pairs of distinct rays in \(B\). For a ray \(x\) outside \(B\), the rays of \(B\cap x^\perp\) project to a set meeting all maximal isotropic planes of the four-dimensional symplectic quotient \(x^\perp/x\). Every such plane lifts to a Lagrangian containing \(x\). The [two-qutrit finite geometry theorem](../formalization/Ame11_3/TwoQutritWeyl.lean) requires at least 11 rays in the projected set, so \(x\) has at least 11 perpendicular neighbors in \(B\). Each of the 364 rays has 120 other perpendicular rays, giving

\[
120m-2e\ge 11(364-m).
\]

Each ray lies in 40 Lagrangians, and a perpendicular pair lies in four, as counted in the symplectic quotients by its ray or plane. Since every Lagrangian \(L\) meets \(B\), \(|L\cap B|-1\le\binom{|L\cap B|}{2}\). Summing over the 1,120 Lagrangians gives \(40m-1120\le4e\). The two inequalities imply \(111m\ge3444\), and hence \(m\ge32\).

## Quantitative subsystem purity

Every pure two-qutrit state has an isotropic plane on which all four nonidentity Weyl moduli exceed \(1/425\). To apply the [rank-nine overlap argument](rank-nine-overlap.md) in this form, assume every plane has a modulus at most \(\epsilon=1/425\). The logical part of that argument uses only the small-modulus cover and yields

\[
4\le \frac{15}{4}+105\epsilon+345\epsilon^2<4.
\]

The inequality uses the exactly checked \(5/24\) affine-plane purity maximum. [Polytope check](../research/check_logical_line.py)

Fix any nondegenerate symplectic two-plane \(U\subseteq V\), interpreted as a one-qutrit subsystem after a logical Clifford change of coordinates. If its marginal has largest eigenvalue \(p\), there is a Schmidt product of one- and two-qutrit vectors with squared overlap \(p\) with the original state. Parseval gives a Weyl ray of modulus at least \(1/2\) on the one-qutrit factor. The preceding two-qutrit bound gives an isotropic plane for the other factor. Their direct sum is a Lagrangian whose nonidentity Weyl moduli in the product state exceed \(1/850\). The trace norm between the original and product pure states is \(2\sqrt{1-p}\), which bounds the change in every Weyl expectation because the Weyls have operator norm one.

Thus every pure three-qutrit state whose zeros meet every Lagrangian has \(p<1-1/1700^2\). Its one-qutrit purity is at most \(p\). If \(t_r\) denotes squared Weyl modulus, this gives the closed linear constraint

\[
\sum_{r\in\mathbb P(U)}t_r\le 1-\frac{3}{2\cdot 1700^2}
\]

on all 7,371 nondegenerate symplectic two-planes. The count follows from the 243 nonperpendicular partners of each ray and 12 ordered ray pairs per plane.

## The lift's zero pattern forces purity one

Write \(V=A\oplus C\), where the original [tensor lift](three-logical-weyl.md) has two-qutrit weights \(a\) on \(A\) and one-qutrit weights on \(C\). Consider any even real weight assignment \(t\) with \(t(0)=1\), \(\mathcal F_Vt=27t\), and \(t(u,v)=0\) whenever \(a(u)=0\). This allows additional zeros and arbitrary real signed entries. Average \(t\) over the symplectic group of \(C\). This preserves its zero requirements and Fourier equation, and preserves the sum of the four ray weights on \(C\). In the averaged assignment write \(f(u)=t(u,0)\) and \(g(u)=t(u,v)\) for any \(v\ne0\). The Fourier transform on the \(C\) factor evaluates to \(f+8g\) at zero and \(f-g\) at each nonzero label. Thus

\[
\mathcal F_A(f+8g)=27f,\qquad \mathcal F_A(f-g)=27g,\qquad
\mathcal F_A(f-4g)=-9(f-4g).
\]

For \(h=f-4g\), the last equation has 41 rows, one for each projective ray and the identity, and 21 columns from the support of \(a\). The [rational certificate](../experiments/r05c-fixed-mask.output.json) combines 15 of those homogeneous rows to yield the linear functional \(h(0)\). Therefore \(h(0)=0\), which forces \(g(0)=1/4\). The four ray weights on \(C\) consequently sum to one in the original assignment. This violates the quantitative subsystem inequality and excludes every pure logical input with all the lift's prescribed zeros. The exclusion also covers symplectic images of that zero pattern.

Run the standalone coefficient check from the repository root.

    python -B -S experiments/weyl_fixed_mask.py experiments/r05c-fixed-mask.output.json --verify
