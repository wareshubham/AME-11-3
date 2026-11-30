# Torsion phase-order bounds for rational amplitude ratios

Let \(S\subseteq\mathbb F_3^3\) be the nonzero computational support of a three-qutrit state. Put \(s=|S|\) and let \(d\) be its affine dimension. Suppose the positive computational magnitudes on \(S\) are proportional to positive rationals and the relative phases are roots of unity. The magnitudes and support can be held fixed while all the existing zero Weyl expectations are preserved with the following phase orders:

- The exponent of \(3\) in the common relative phase order is at most \(1+\lfloor\log_3(2^{s-1})\rfloor\).
- For a prime \(p\ne 3\) with \(p\le s\), its exponent is at most \(1+\lfloor\log_p(2^{s-1-d})\rfloor\).
- Every prime \(p>s\) other than three can be removed.

In particular, at full support the bound from the [equal-magnitude torsion argument](three_logical_torsion_order.md) holds without equality of the magnitudes. For an eleven-qutrit Clifford encoder with eight fixed stabilizer ancillas, exact AME existence within a fixed rational-ratio magnitude profile and with torsion relative phases is equivalent to existence within the bounded phase set for that profile.

## Preserving the Weyl zeros

Translate the computational labels so \(0\in S\), and anchor the phase there. Label translation is a Clifford operation, so its inverse transports the preserved zero set back to the original coordinates. Write the normalized amplitudes as \(c\,r_x z_x\), where \(c>0\) is common, \(r_x\) is positive rational, and \(z_x\) is a root of unity. Up to the common factor \(c^2\), the Weyl sum for \((a,b)\) is
\[
\sum_{x\in S,\ x+a\in S} r_xr_{x+a}\,z_x\overline{z_{x+a}}\omega^{b\cdot x}.
\]
An empty sum stays zero. For any nonempty zero sum and any primary phase component of order \(p^r\), carry out the sector decomposition in the [equal-magnitude proof](three_logical_torsion_order.md#what-an-exact-zero-requires). The only change is multiplication of each coefficient by \(r_xr_{x+a}\). The coefficient field is unchanged because these factors are rational. In particular, the coefficient sums in the \(p\) sectors of each residue class are still equal, by divisibility by the same cyclotomic polynomial. For \(p>s\) and \(p\ne3\), every class has an empty sector. The sector sums then all vanish, and erasing the primary phase component preserves the zero. The prime three is treated separately so that the Weyl character is retained.

For smaller primes, and for three, take all pivot comparisons from the zero rays as in the equal-magnitude proof. Each comparison only uses variables in \(S\), and the one at zero is anchored. The resulting integer matrix \(A\) therefore has \(s-1\) columns. Every row is a signed difference of two directed incidence rows on the vertices in \(S\). A rank-\(k\) minor is bounded by \(2^k\), by expanding each row choice and using the \(0,\pm1\) minors of a directed incidence matrix. The kernel of \(A\) modulo three contains the restrictions to \(S\) of all linear functions on the label space, since a difference in direction \(a\) is constant for such a function. Because \(0\in S\), these restrictions have dimension \(d\). Thus at least \(\max(0,k-(s-1-d))\) of the \(k\) nonzero Smith invariants are divisible by three.

For \(p\ne3\) the \(p\)-part of any nonzero Smith invariant is consequently at most \(2^k/3^{\max(0,k-(s-1-d))}\le 2^{s-1-d}\). At \(p=3\), use \(2^k\le 2^{s-1}\). The Smith-form solvability argument from the equal-magnitude proof applies verbatim to the resulting pivot system. One more than the largest \(p\)-adic valuation suffices for the replacement exponent. If the matrix has rank zero there are no nonzero invariants, and exponent one suffices. The replacement preserves the relative sector differences within each original residue class. Its weighted sum therefore vanishes independently of the other classes, even if the new primary order merges residue classes.

Apply the replacements for all primary components in succession. Each one preserves every already vanishing Weyl sum and fixes every magnitude. It follows that all low-weight physical Weyl expectations pulled back through a fixed Clifford encoder retain their zeros, since the fixed ancilla expectation factors out. This proves the stated equivalence for each fixed magnitude profile. The unrestricted AME problem and the unrestricted magnitude choice remain open.
