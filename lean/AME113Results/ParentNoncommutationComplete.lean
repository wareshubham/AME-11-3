import AME113Results.PhysicalLowDegreeParities
import AME113Results.PhysicalRoundedWeylFamily
import AME113Results.RoundedWeylRankCaps
import AME113Results.PauliCutCount
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The full physical robust noncommutation theorem

Every operator, overlap deficit, approximate parity, common Weyl label, and
shortened code in this proof is constructed from the actual AME state.
The only external mathematical premise is the explicit Danielsen distance
classification statement already used throughout the project.
-/

namespace AME113Results.ParentNoncommutationComplete

open OpenQuantumProblem35 SixSiteCuts ParentNoncommutationPhysical PhysicalLowDegreeParities
open PhysicalRoundedWeylFamily RoundedWeylRankCaps PauliShortening ParentWeylSupport Finset

noncomputable section

/-- The actual low-degree cut family is represented by distinct six-site
supports in a physically constructed rank-capped ternary label space. -/
theorem low_cut_count_le (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) : (lowCuts ψ).card ≤ 159 := by
  let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨p,hp⟩ := exists_low_cut_family hψ hζ
  obtain ⟨φ,hφ,w,c,hsupport,herror⟩ := exists_common_weyl_family hψ hζ (lowCuts ψ) p hp
  have hcap := rankCapped_span_of_errors hD hφ hζ w c herror
  apply cut_family_card_le hcap (lowCuts ψ)
  intro B hB
  refine ⟨w ⟨B,hB⟩,Submodule.subset_span ⟨⟨B,hB⟩,rfl⟩,hsupport ⟨B,hB⟩⟩

/-- **NC-06, full physical theorem.** Among the actual 1,386 unordered
one-site-overlap pairs of six-site AME parent projectors, at least 303 have
normalized squared commutator norm strictly greater than `2/125423842527`.
There are no assumed rounding operators, codes, Gram certificates, or
analytic bridge hypotheses. -/
theorem physical_parent_noncommutation_density (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    303 ≤ (largeEdges ψ).card := by
  apply selected_edge_density
  exact low_cut_count_le hD hψ

end
end AME113Results.ParentNoncommutationComplete
