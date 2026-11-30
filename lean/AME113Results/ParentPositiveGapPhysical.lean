import AME113Results.ParentProjectedNorm
import AME113Results.ParentWeylEnergy
import AME113Results.ParentRayleighGap
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The strict positive gap of the actual AME parent Hamiltonian

All quantum ingredients are derived from `IsAME`: the physical six-site
projections, their common ground algebra and sectors, strict sector impurity,
the local Weyl trial energy, and the actual kernel projection.  The final
bound is for the smallest positive eigenvalue of that physical Hamiltonian.
-/

namespace AME113Results.ParentPositiveGapPhysical

open OpenQuantumProblem35 Finset ParentHamiltonianPhysical ParentGroundProjection
  ParentProjectedNorm ParentPhysicalImpurity ParentWeylTrials ParentRayleighGap
open scoped BigOperators Matrix ComplexOrder

noncomputable section

theorem parentHamiltonian_trace {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    Matrix.trace (parentHamiltonian ψ) = 118098 := by
  rw [parentHamiltonian, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.trace_sub, Matrix.trace_one, card_config, parentProjector_trace hψ,
    sum_const, card_univ, SixSiteCuts.card_cut, nsmul_eq_mul, smul_eq_mul]
  norm_num

theorem parentHamiltonian_ne_zero {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    parentHamiltonian ψ ≠ 0 := by
  intro hz
  have ht := parentHamiltonian_trace hψ
  rw [hz, Matrix.trace_zero] at ht
  norm_num at ht

/-- Every smallest positive eigenvalue of the physical normalized parent
Hamiltonian satisfies the strict bound in PG-07. -/
theorem physical_parent_positive_gap_bound {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {δ : ℝ} (hδ : IsPositiveGap (parentHamiltonian ψ)
      (parentHamiltonian_posSemidef hψ).isHermitian δ) : δ < (245/526 : ℝ) := by
  let D : SixSet := ⟨{0,1,2,3,4,5}, by decide⟩
  let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hpoint (i : Fin 11) (u : Trit × Trit) :=
    kernel_projection_rayleigh (parentHamiltonian ψ) (groundProjection hψ D)
      (parentHamiltonian_posSemidef hψ) (groundProjection_isStarProjection hψ D)
      (groundProjection_kernel_iff hψ D) δ hδ.2.2 (trial ζ ψ i u)
  have hs := sum_le_sum (s := (univ : Finset (Fin 11)))
    (fun i _ => sum_le_sum (s := (univ : Finset (Trit × Trit))) (fun u _ => hpoint i u))
  simp_rw [← mul_sum] at hs
  rw [perpendicular_trial_norm_sum hψ D hζ, parent_trial_energy_sum hζ hψ] at hs
  exact ParentPositiveGap.variational_gap_bound (averageSectorImpurity_strict hψ D) hs

/-- The actual least positive eigenvalue, selected from the finite spectrum. -/
def physicalParentGap {ψ : StateVector 11 3} (hψ : IsAME ψ) : ℝ :=
  Classical.choose (exists_positive_gap (parentHamiltonian ψ)
    (parentHamiltonian_posSemidef hψ) (parentHamiltonian_ne_zero hψ))

theorem physicalParentGap_spec {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    IsPositiveGap (parentHamiltonian ψ) (parentHamiltonian_posSemidef hψ).isHermitian
      (physicalParentGap hψ) :=
  Classical.choose_spec (exists_positive_gap (parentHamiltonian ψ)
    (parentHamiltonian_posSemidef hψ) (parentHamiltonian_ne_zero hψ))

theorem physicalParentGap_pos {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    0 < physicalParentGap hψ := (physicalParentGap_spec hψ).1

/-- PG-07, with the Hamiltonian and its positive gap constructed from `ψ`. -/
theorem physical_parent_gap_strict {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    physicalParentGap hψ < (245/526 : ℝ) :=
  physical_parent_positive_gap_bound hψ (physicalParentGap_spec hψ)

end

end AME113Results.ParentPositiveGapPhysical
