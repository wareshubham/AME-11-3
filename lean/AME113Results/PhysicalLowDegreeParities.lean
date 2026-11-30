import AME113Results.ParentProductParity
import AME113Results.NCRoundingConstants

/-! Actual low-degree vertices supply the physical approximate product parities. -/

namespace AME113Results.PhysicalLowDegreeParities

open OpenQuantumProblem35 SixSiteCuts ParentNoncommutationPhysical ParentCommutatorGram
open ParentProductParity ParentQuantumBlocks ApproximateProductParity ProductUnitaryAlgebra
open NCRoundingConstants Finset
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 4096

def lowCuts (ψ : StateVector 11 3) : Finset Cut :=
  univ.filter fun B => ((largeEdges ψ).filter (Incident B)).card < 2

theorem edgeEnergy_edgeOfDart (ψ : StateVector 11 3) (d : Dart) :
    edgeEnergy ψ (edgeOfDart d) =
      parentCommutatorEnergy ψ d.val.1 (neighbor d.val.1 d.val.2 d.property) := by
  by_cases hd : forward d
  · have he : edgeOfDart d = ⟨d,hd⟩ := by simp [edgeOfDart,dartEdgeEquiv,hd]
    rw [he]
    rfl
  · have he : edgeOfDart d = ⟨reverse d,forward_reverse hd⟩ := by
      simp [edgeOfDart,dartEdgeEquiv,hd]
    rw [he]
    change parentCommutatorEnergy ψ (reverse d).val.1 (reverse (reverse d)).val.1 = _
    rw [reverse_reverse]
    exact parentCommutatorEnergy_symm ψ _ _

theorem large_dart_iff {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    edgeOfDart ⟨(B,i),hi⟩ ∈ largeEdges ψ ↔ eta < gramDeficit ψ B i hi := by
  simp only [largeEdges,mem_filter,mem_univ,true_and]
  rw [edgeEnergy_edgeOfDart,parent_commutator_energy_eq_gramDeficit hψ]
  dsimp only [eta]
  constructor <;> intro h <;> linarith

attribute [local irreducible] largeEdges edgeOfDart gramDeficit

theorem large_incident_dart {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (hbad : eta < gramDeficit ψ B i hi) :
    edgeOfDart ⟨(B,i),hi⟩ ∈ (largeEdges ψ).filter (Incident B) := by
  classical
  simp only [Finset.mem_filter]
  constructor
  · apply Iff.mpr (@large_dart_iff ψ hψ B i hi)
    exact hbad
  · exact source_incident_edgeOfDart (⟨(B,i),hi⟩ : Dart)

/-- A cut with fewer than two large incident edges has a choice of shared
site such that all other five overlap deficits are small. -/
theorem low_cut_five_small {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (hB : B ∈ lowCuts ψ) :
    ∃ (k : Fin 11) (hk : k ∈ B.val),
      ∀ i : Fin 5, gramDeficit ψ B (otherSites B k hk i)
        (mem_of_mem_erase (otherSites B k hk i).property) ≤ eta := by
  classical
  have hcard : ((largeEdges ψ).filter (Incident B)).card ≤ 1 := by
    have hh := (mem_filter.mp hB).2
    omega
  have hone := card_le_one.mp hcard
  by_cases hbad : ∃ i : B.val, eta < gramDeficit ψ B i.val i.property
  · obtain ⟨k,hkbad⟩ := hbad
    refine ⟨k.val,k.property,fun i => ?_⟩
    apply le_of_not_gt
    intro hibad
    have hkedge : edgeOfDart (⟨(B,k.val),k.property⟩ : Dart) ∈
        (largeEdges ψ).filter (Incident B) := by
      exact @large_incident_dart ψ hψ B k.val k.property hkbad
    let j := otherSites B k.val k.property i
    have hjB : j.val ∈ B.val := mem_of_mem_erase j.property
    have hjedge : edgeOfDart (⟨(B,j.val),hjB⟩ : Dart) ∈
        (largeEdges ψ).filter (Incident B) := by
      exact @large_incident_dart ψ hψ B j.val hjB hibad
    have he := congrArg commonSite (hone _ hkedge _ hjedge)
    rw [commonSite_edgeOfDart,commonSite_edgeOfDart] at he
    exact (ne_of_mem_erase j.property) he.symm
  · have hnonempty : B.val.Nonempty := card_pos.mp (by rw [B.property]; norm_num)
    obtain ⟨k,hk⟩ := hnonempty
    refine ⟨k,hk,fun i => ?_⟩
    apply le_of_not_gt
    intro hi
    exact hbad ⟨⟨otherSites B k hk i,mem_of_mem_erase (otherSites B k hk i).property⟩,hi⟩

/-- Every actual low-degree cut has a genuine product parity with the exact
published error constant. -/
theorem exists_low_cut_parity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (B : Cut) (hB : B ∈ lowCuts ψ) :
    ∃ p : Data ζ B, stateError (p.unitary hζ.pow_eq_one) ψ ≤ epsilon := by
  obtain ⟨k,hk,hsmall⟩ := low_cut_five_small (ψ := ψ) hψ B hB
  obtain ⟨p,hp⟩ := exists_product_parity_at_threshold hψ hζ B k hk hsmall
  refine ⟨p,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) epsilon_nonneg).mp
  rw [epsilon_sq]
  exact hp

theorem exists_low_cut_family {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ p : (B : lowCuts ψ) → Data ζ B.val,
      ∀ B : lowCuts ψ, stateError ((p B).unitary hζ.pow_eq_one) ψ ≤ epsilon := by
  exact Classical.axiomOfChoice (fun B : lowCuts ψ => exists_low_cut_parity (ψ := ψ) hψ hζ B.val B.property)

end
end AME113Results.PhysicalLowDegreeParities
