# Cross-sign coherence equations for conditioned overlaps

A four-copy model that keeps coherences between local paired-swap signs has additional exact equations from the flat Schmidt spectrum. These equations couple different retained sign words at the same labeled cut. The [conditioned overlap Gram](four_copy_overlap_grams.md) and its [antisymmetric unpooled specialization](unpooled-antisymmetric-grams.md) use the equal-retained-word entries of this larger matrix.

Let \(U\) have at least six sites, \(L=U^c\), and \(r=3^{|L|}\). In two copies, let \(B\) range over exact swap sign words on \(L\). Let \(R_B\) be the unnormalized two-copy state on \(U\) after projecting onto that sign word on \(L\). Let \(P_\alpha\) be the projector for an exact swap sign word \(\alpha\) on \(U\). Define
\[
 W^{BC}_{\alpha\beta}
   =\operatorname{Tr}(P_\alpha R_B P_\beta R_C).
\]
The diagonal \(W^{BC}_{\alpha\alpha}\) is the usual unnormalized overlap. The full table obeys the exact row rules
\[
 \sum_\beta W^{BC}_{\alpha\beta}
   =\frac{\mathbf1_{B=C}}{r^2}\,p(B,\alpha).
 \tag{1}
\]
Here \(p(B,\alpha)\) is the known two-copy probability of the complete labeled sign word.

## Orthogonal conditioned spaces

The state \(\psi^{\otimes2}\) is maximally entangled across its Schmidt support on \(U\) and the full pair-copy space on \(L\), because \(\rho_L=I/r\). With Schmidt isometry \(V\) out of the latter space, \(R_B=V\Pi_B^{\mathsf T}V^\dagger/r^2\), where \(\Pi_B\) is the swap-word projector on \(L\). The \(\Pi_B\) are mutually orthogonal. Hence \(R_B R_C=\mathbf1_{B=C} R_B/r^2\). Summing the middle projector over the complete set of retained words proves (1).

The global swap also implies that \(R_B\) is supported on the retained total parity matching \(B\). Thus \(W^{BC}_{\alpha\beta}=0\) unless the parities of \(B,C,\alpha,\beta\) all agree. It is enough to sum over that parity class in (1). In particular, distinct outside words impose exact cancellation of the diagonal overlap against the retained cross-sign coherences.

## Joint positivity of the resolved terms

For fixed \(\alpha,\beta\), the matrix in \(B,C\) is positive semidefinite because it is the Hilbert–Schmidt Gram of the blocks \(P_\beta R_B P_\alpha\). For \(\alpha\ne\beta\), these are off-diagonal blocks. Their Gram may have negative off-diagonal entries while retaining positivity. With attention restricted to real moments, its real part is still positive semidefinite.

Each \(W^{BC}_{\alpha\beta}\) is a four-copy expectation. On \(L\) project the first pair onto \(B\) and the second pair onto \(C\). On \(U\) exchange the two pairs after inserting the projections \(P_\alpha,P_\beta\) on their respective spaces. The identity for the trace of a swapped tensor product gives the formula. For real moments take the Hermitian part of this operator. When \(\alpha\) and \(\beta\) differ, pair exchange can flip the two local signs and the expression uses coherences beyond the diagonal nine-outcome law.

As a check, summing the resolved Gram matrices over \(\beta\ne\alpha\) gives the positive matrix
\[
 \operatorname{diag}_{B}(p(B,\alpha)/r^2)
       -(W^{BC}_{\alpha\alpha})_{B,C}.
\]
This aggregate condition already follows from the nonnegative diagonal-word overlaps and the weighted row bounds in the earlier overlap analysis. Equations (1) and positivity of the individual \((\alpha,\beta)\) Gram matrices supply a way to retain the coherence distribution in a full profile model. They can be summed over labeled choices before applying PSD, since both statements are linear matrix conditions. Feasibility of the resulting constraints has yet to be tested.
