# Exact cyclic ternary phase searches

The ansatz is the normalized state with amplitudes \(3^{-11/2}\omega^{f(x)}\), where \(x\in\mathbb F_3^{11}\) and \(\omega=e^{2\pi i/3}\). The scored families impose invariance under cyclic site translations. The target remains unrestricted AME(11,3).

## Cubic Gauss criterion

For a five-site cut, group the variables into row entries \(s\in\mathbb F_3^5\) and complementary entries \(y\in\mathbb F_3^6\). If \(f\) has degree at most three, the phase difference for a nonzero row shift \(d\) has the form

\[
f(s+d,y)-f(s,y)
= y^{\mathsf T}Q_d y+(\ell_d+L_ds)^{\mathsf T}y+c_{d,s},
\]

where \(Q_d\) is symmetric. The derivative kills the terms entirely in \(y\), leaving a quadratic in \(y\) with a linear part affine in \(s\). Over \(\mathbb F_3\), the character sum over \(y\) vanishes precisely when \(\ell_d+L_ds\) is nonzero on \(\ker Q_d\). If it is zero on the kernel, split off the kernel and complete the square on the nondegenerate quotient. Each one-dimensional nondegenerate Gauss sum has magnitude \(\sqrt{3}\), so the squared magnitude of the sum is \(3^{12-\operatorname{rank}Q_d}\).

Since \((\ker Q_d)^\perp=\operatorname{im}Q_d\), the rows at shift \(d\) are all orthogonal precisely when \(\ell_d\notin\operatorname{im}[Q_d\ L_d]\). Otherwise the admissible \(s\) form an affine space of dimension \(5-\operatorname{rank}[Q_d\ L_d]+\operatorname{rank}Q_d\), by rank-nullity in the quotient by \(\operatorname{im}Q_d\). Thus, writing \(R=\operatorname{rank}[Q_d\ L_d]\), the total purity excess from the ordered off-diagonal entries at shift \(d\) is \(3^{-5-R}\). The exact scaled cut defect \(3^{11}(\operatorname{Tr}\rho_A^2-1/243)\) receives \(2\cdot 3^{6-R}\) from each unordered pair of shifts \(\{d,-d\}\) with nonzero contribution. The calculation generalizes the character-sum image exclusion used for coupled sectors of seven-party AME states. [Shi et al., Equations 20–30](https://arxiv.org/html/2608.01011v1#S0.E20)

## Global cubic exclusion and pilot

An existing [antipodal phase proof](antipodal-phase-obstruction.md) excludes every degree-at-most-three ternary phase of this form, without assuming cyclic symmetry. There is a short independent check of its key step for third roots. Write \(f=q+g\) up to a constant, with \(q\) homogeneous quadratic and \(g(-x)=-g(x)\). The quadratic reference has a stabilizing Weyl label for each translation \(a\). Dividing its expectation on the candidate by its reference eigenvalue gives \(3^{-11}\sum_x\omega^{g(x)-g(x+a)}\), up to complex conjugation from the Weyl convention. The map \(x\mapsto -x-a\) fixes the exponent and has exactly one fixed point. The three exponent counts therefore have exactly one odd member. A zero sum of third roots requires three equal counts, which cannot have this parity. Every reference stabilizer label retains a nonzero expectation. Danielsen's classification yields a nonidentity reference stabilizer of weight at most five, so some five-site marginal fails. [Danielsen, Section VI](https://arxiv.org/abs/1106.2428)

The cubic pilot verifies the Gauss arithmetic on 25 monomial orbits, two nonzero coefficients, and 243 quadratic baselines. We omit linear phases and one-site quadratic phases because they are local diagonal unitaries. Each degree-three monomial uses distinct-site exponents at most two after reducing exponents as functions on \(\mathbb F_3\). Cyclic translation has free orbits of size eleven on monomials of degree three and on five-site cuts. Thus the candidate count is 12,150, evaluated over 42 cut representatives and 121 unoriented shifts per cut.

The controls give an exact AME(10,3) circulant phase on all 252 cuts, with distance coefficients \((2,1,0,1,1)\). Direct character summation checks every unoriented shift on a representative of each cyclic cut orbit. The eleven-qutrit Danielsen graph \(\alpha=0\) gives 456 exact cuts and six of rank four. Each failed cut has one pair of nonzero row shifts, verified by direct summation. A cubic fixture exercises both kinds of mixed cubic derivatives and compares 972 exact Fourier entries with direct sums. [Dahbi, Proposition 5](https://arxiv.org/html/2605.05167v3#S5)

All 12,150 candidates fail. The minimum worst-cut defect is \(248/177147\). Among those attaining it, the minimum mean defect is \(8954/(42\cdot177147)\). Sixty candidates tie on both values. A first optimum is the cyclic orbit of \(x_0x_1x_2\) with coefficient one atop quadratic distance coefficients \((0,0,0,2,1)\), with zero exact five-site cuts. [Registration](../experiments/cyclic-cubic-phase.manifest.json) · [Output](../experiments/cyclic-cubic-phase.output.jsonl) · [Checkpoint](../experiments/cyclic-cubic-phase.checkpoint.jsonl)

The antipodal obstruction already covers combinations of two or more cubic monomial orbits. The next pilot tests quartic perturbations, whose nonlocal even part can escape the third-root pairing argument.
