# Compressed sector effects in the four-copy model

An exact rational witness satisfies the [full Gram conditions](four_copy_full_gram_sdp.md), 756 additional linear relations, and 3,868 tightened count bounds derived from the compressed sector effects. The witness has 9,344 positive count weights. The previous full Gram witness violated 723 of these relations and 16 aggregate bounds.

## Exact Hilbert–Schmidt Gram matrices

Fix one assignment of the local irreducible representations \([4],[31],[22],[211]\) to the eleven sites. Let \(a\) count their multiplicities in this assignment. Ignore the Schur multiplicity spaces, on which the diagonal copy permutations act as identity. On the tensor product of the representation spaces, write \(U_g\) for the diagonal action of \(g\in S_4\) and \(P_a=24^{-1}\sum_g U_g\) for the invariant projector. For an admissible joint count \(n\) in this profile, let \(D_n\) sum the rank-one sign-word projectors of that count. The effects \(E_n=P_a D_n P_a\) on the invariant space sum to its identity.

Put \(H=\langle (12),(34)\rangle\). Both simultaneous swap parities are even for each admissible count, so \(D_n U_\alpha=U_\alpha D_n=D_n\) for every \(\alpha\in H\). Expanding the two group averages gives
\[
\operatorname{Tr}(E_n E_m)=24^{-2}\sum_{g,h\in S_4}
  \operatorname{Tr}(D_n U_g D_m U_h).
\]
The summand depends only on the two \(H\)-double cosets of \(g,h\). The algorithm enumerates the three double cosets of sizes \(4,4,16\). Thus this sum needs nine terms with their coset weights.

For a local representation \(\lambda\) and sign characters \(\epsilon_i,\epsilon_j\) of \(H\), the trace of the two local sign projectors interleaved with \(g,h\) is
\[
T_{ij}=\frac{1}{16}\sum_{\alpha,\beta\in H}
  \epsilon_i(\alpha)\epsilon_j(\beta)\chi_\lambda(\alpha g\beta h).
\]
If the two sign counts in the representation are \(r,c\), summing over the sign words contributes
\[
\binom{|r|}{r}\,[z^c]\prod_i\Bigl(\sum_j T_{ij}z_j\Bigr)^{r_i}.
\]
The multinomial counts first words and the coefficient counts second words against a fixed first word. Multiplying across the four representations and summing over the double cosets gives the Gram entries with common denominator \(24^2\,16^{11}\). The row sums give the traces of the effects. The verifier also checks those traces directly from the single projector character formula.

Exchanging the two copy pairs sends \(D_n\) to \(D_{n'}\) by conjugation and is identity on the invariant space, hence \(E_n=E_{n'}\). The calculation groups the counts into exchange orbits and uses the sum of the effects in each orbit. Assignment permutations give unitarily equivalent operators, so the same relations and bounds apply after summing over assignments and multiplicity spaces.

## Relations and spectral bounds

For each of the 340 profiles, let \(G\) denote the Hilbert–Schmidt Gram of the orbit effects \(F_i=\sum_{n\in i}E_n\). An integer vector \(u\) in \(\ker G\) gives \(\|\sum_i u_i F_i\|_{\rm HS}^2=0\). Tracing the zero operator against the profile state gives the same linear relation among orbit probabilities. In each of the 12 rank-one profiles the previous trace caps already fix the orbit probabilities, since the effects are scalars summing to one. For the other profiles, integer nullspace calculations give 756 additional equations following the copy-pair identification. The Gram also recovers the equality of the two four-standard sector effects.

For one orbit effect write \(r=\operatorname{Tr}P_a\), \(\tau=\operatorname{Tr}F_i\) and \(\kappa=\operatorname{Tr}F_i^2\) on the invariant space. If \(r>1\) and \(x\) is the largest eigenvalue, Cauchy–Schwarz for the other \(r-1\) eigenvalues gives \((\tau-x)^2\le(r-1)(\kappa-x^2)\). Therefore
\[
x\le \min\left(1,\tau,\sqrt\kappa,\frac{\tau+\sqrt{(r-1)(r\kappa-\tau^2)}}{r}\right).
\]
Applying this bound to the profile state gives an upper bound on the orbit probability divided by profile probability. Rounding each square root upwards to a multiple of \(2^{-24}\) preserves validity. Exchange symmetry divides the aggregate cap equally among the counts of the orbit. A [Lean formalization](../formalization/Ame11_3/FourCopyPairOverlaps.lean) verifies the zero-norm implication and the scalar inequality yielding the last spectral bound.

## Certificates

The conic search used supports from earlier certificates and added the count pairs in small represented profiles. It imposed all 756 relations and 3,868 caps in addition to the full Gram model. Exact correction of the first rounded point left a small negative coordinate. Removing numerical bundle weights below \(10^{-13}\) and repeating the correction gave a rational witness. The verifier checks 5,359 equalities, 1,973 overlap and marginal inequalities, all profile caps, 182 unreduced Gram blocks and 72 centered blocks. The witness satisfies the four-standard equality with positive mass on both sectors.

Run from the repository root. Certificate generation for the relation basis uses FLINT. The following verification commands use the Python standard library.

```sh
python -S experiments/four_copy_profile_effects.py \
  certificates/four_copy_profile_effects.json.gz \
  --seed certificates/four_copy_full_gram_sdp.json.gz --verify
python -S experiments/four_copy_full_gram_sdp.py \
  certificates/four_copy_profile_gram_sdp.json.gz \
  --profiles certificates/four_copy_profile_effects.json.gz --verify
```

One stronger condition uses a single positive density operator for all outcomes in a profile. For a profile of positive mass, let \(q_i=\operatorname{Tr}(\rho F_i)\) denote the conditional orbit probabilities and let \(\tau_i=\operatorname{Tr}F_i\). Since \(\operatorname{Tr}(\rho-I/r)^2\le 1-1/r\), the Hilbert–Schmidt Cauchy–Schwarz inequality yields
\[
\left(u^T(q-\tau/r)\right)^2
\le (1-1/r)\,u^T(G-\tau\tau^T/r)u
\]
for all real \(u\). This couples outcomes beyond the individual orbit caps tested here. The rational witness certifies feasibility of the stated relaxation. Unrestricted AME(11,3) remains open.
