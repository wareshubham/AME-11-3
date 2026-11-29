# A congruence obstruction for arbitrary prime-power phase choices

Let C be any affine ternary support in eleven coordinates, translated to a
linear subspace of dimension k by local symbol shifts. Set omega=exp(2 pi i/3).
Use the unnormalized stabilizer reference phi(x)=omega^Q(x) on C and zero
elsewhere, with Q a ternary quadratic form. As in antipodal-phase-obstruction.md,
all 11 independent stabilizer labels have a maximal commuting span. Danielsen's
classification guarantees a nonidentity label of weight at most five in that
span. An AME state must have zero expectation at every such label.
[Danielsen, section VI](https://www.codetables.de/larsed/gf9selfdual.pdf)

## Arbitrary phases of order dividing a prime power

Fix a prime p distinct from three and an integer r>=1. Multiply each nonzero
reference entry independently by any p^r-th root of unity. For any reference
stabilizer Pauli P, the unnormalized expectation, up to its reference
eigenphase, is a sum of exactly 3^k such roots: the translation part of P
permutes C, and the quadratic reference phase cancels term by term. If the
sum vanished, its multiplicity polynomial F would be divisible over the
integers by the monic cyclotomic polynomial Phi_(p^r). Evaluation at one
would give p dividing F(1)=3^k since Phi_(p^r)(1)=p. This is impossible.
In particular no antipodal symmetry condition on the new phases is needed.

## Unequal magnitudes and terms outside C

Here is a sufficient exclusion test on unnormalized algebraic amplitudes.
Let O be the ring of integers of a cyclotomic field containing all roots used.
Take a vector

    v(x) = phi(x) s(x) + p b(x)

with b(x) arbitrary in O on all eleven-site strings, and s(x) any p^r-th
root on C. The expression phi(x)s(x) is zero off C. For any prime ideal
above p, reduction has characteristic p and every p^r-th root maps to one,
since X^(p^r)-1=(X-1)^(p^r) in that field. The same statement applies to
the conjugates of the roots. Both p b and its complex conjugate vanish
after reduction; no invariance assumption on the chosen prime ideal under
conjugation is required. All entries of the Pauli are integral. Thus the
numerator v* P v reduces to the reference eigenphase times 3^k, nonzero
in the residue field. Normalizing v cannot make that expectation vanish.
The deformation can change magnitudes, introduce entries outside C, and
remove the actual stabilizer symmetry. The condition is a sufficient test,
not a characterization of algebraic amplitudes.

For p=2 there is a further extension. Replace phi(x) on C by phi(x) h(x),
where h has root-of-unity values and h(-x)=conjugate(h(x)). Keep s and b
as above. In characteristic two, the reference numerator after cancellation
of s and the even corrections has paired equal contributions under
x -> -x-a, where a is the translation part of P. These pairs vanish in
the residue field while the unique fixed point contributes a nonzero root
of unity. Thus the low-weight expectation again survives. For example,
arbitrary sign masks or fourth-root masks may be applied to the previously
excluded cubic-phase family; even cyclotomic-integer corrections may also
be made at arbitrary strings. General continuous perturbations are open.
Independent review pending.
