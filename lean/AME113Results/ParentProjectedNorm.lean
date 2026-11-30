import AME113Results.ParentPhysicalImpurity
import AME113Results.ParentGroundProjection
import AME113Results.ParentSectorLocalExpectations
import AME113Results.ParentWeylTrials

/-! The exact perpendicular norm of the ninety-nine physical local Weyl trials. -/

namespace AME113Results.ParentProjectedNorm

open OpenQuantumProblem35 Finset AS ParentHamiltonianPhysical ParentSectorAlgebra
  ParentSectorMarginals ParentSectorImpurity ParentPhysicalImpurity ParentGroundProjection
  ParentSectorLocalExpectations ParentWeylPurity ParentWeylTrials
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

def singletonLabelEquiv (i : Fin 11) : (Trit × Trit) ≃ SubLabel ({i} : Finset (Fin 11)) where
  toFun u _ := u
  invFun u := u ⟨i, mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv u := by
    funext j
    change u ⟨i, mem_singleton_self i⟩ = u j
    apply congrArg u
    exact Subtype.ext (mem_singleton.mp j.property).symm

theorem singleSiteLabel_eq_extend (i : Fin 11) (u : Trit × Trit) :
    singleSiteLabel i u = extendLabel {i} (singletonLabelEquiv i u) := by
  funext k
  by_cases hk : k = i <;> simp [singleSiteLabel, extendLabel, singletonLabelEquiv, hk]

theorem sector_trial_parseval {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (i : Fin 11) :
    (∑ u : Trit × Trit, ‖⟪normalizedSector hψ D j,trial ζ ψ i u⟫_ℂ‖^2) =
      3*sectorWeight hψ D j*purity {i} (normalizedSector hψ D j) := by
  have hp := sector_local_weyl_parseval hψ D j hζ ({i} : Finset (Fin 11)) (by simp)
  simp only [card_singleton, pow_one] at hp
  calc
    _ = ∑ u : Trit × Trit,
        ‖⟪normalizedSector hψ D j,matrixAct
          (weylMatrix ζ (extendLabel {i} (singletonLabelEquiv i u))) ψ⟫_ℂ‖^2 := by
      simp only [trial, singleSiteLabel_eq_extend]
    _ = ∑ u : SubLabel ({i} : Finset (Fin 11)),
        ‖⟪normalizedSector hψ D j,matrixAct (weylMatrix ζ (extendLabel {i} u)) ψ⟫_ℂ‖^2 :=
      Equiv.sum_comp (singletonLabelEquiv i)
        (fun u : SubLabel ({i} : Finset (Fin 11)) =>
          ‖⟪normalizedSector hψ D j,matrixAct (weylMatrix ζ (extendLabel {i} u)) ψ⟫_ℂ‖^2)
    _ = _ := by rw [hp]; unfold sectorWeight; ring

theorem trial_norm_sq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (i : Fin 11) (u : Trit × Trit) :
    ‖trial ζ ψ i u‖^2 = 1 := by
  rw [trial, matrixAct_norm_of_unitary _ (weyl_conjTranspose_mul_self hζ.pow_eq_one _), hψ.1]
  norm_num

theorem sector_purities_sum {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    (∑ i : Fin 11, purity {i} (normalizedSector hψ D j)) = 11-sectorImpurity hψ D j := by
  unfold sectorImpurity
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The exact total squared ground-space component of all local Weyl trials. -/
theorem projected_trial_norm_sum {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (∑ i : Fin 11, ∑ u : Trit × Trit,
      ‖matrixAct (groundProjection hψ D) (trial ζ ψ i u)‖^2) =
        33-3*averageSectorImpurity hψ D := by
  have ho := normalizedSector_orthonormal hψ D
  change (∑ i : Fin 11, ∑ u : Trit × Trit,
    ‖matrixAct (frameProjection (normalizedSector hψ D)) (trial ζ ψ i u)‖^2) = _
  simp_rw [frameProjection_norm_sq _ ho]
  calc
    _ = ∑ i : Fin 11, ∑ j : Sector hψ D, ∑ u : Trit × Trit,
        ‖⟪normalizedSector hψ D j,trial ζ ψ i u⟫_ℂ‖^2 := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ j : Sector hψ D, ∑ i : Fin 11, ∑ u : Trit × Trit,
        ‖⟪normalizedSector hψ D j,trial ζ ψ i u⟫_ℂ‖^2 := sum_comm
    _ = ∑ j : Sector hψ D, 3*sectorWeight hψ D j*(11-sectorImpurity hψ D j) := by
      apply sum_congr rfl
      intro j _
      simp_rw [sector_trial_parseval hψ D j hζ]
      rw [← mul_sum, sector_purities_sum]
    _ = 33*(∑ j : Sector hψ D, sectorWeight hψ D j) -
        3*∑ j : Sector hψ D, sectorWeight hψ D j*sectorImpurity hψ D j := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [sectorWeight_sum, mul_one]; rfl

/-- The physical trial denominator is exactly `66+3U`, where `U` is the
rank-weighted impurity derived from the actual ground sectors. -/
theorem perpendicular_trial_norm_sum {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (∑ i : Fin 11, ∑ u : Trit × Trit,
      ‖trial ζ ψ i u-matrixAct (groundProjection hψ D) (trial ζ ψ i u)‖^2) =
        66+3*averageSectorImpurity hψ D := by
  have ho := normalizedSector_orthonormal hψ D
  have hpoint (i : Fin 11) (u : Trit × Trit) :
      ‖trial ζ ψ i u-matrixAct (groundProjection hψ D) (trial ζ ψ i u)‖^2 =
        1-‖matrixAct (groundProjection hψ D) (trial ζ ψ i u)‖^2 := by
    change ‖trial ζ ψ i u-matrixAct (frameProjection (normalizedSector hψ D)) (trial ζ ψ i u)‖^2 = _
    rw [frameProjection_perp_norm_sq _ ho, trial_norm_sq hψ hζ,
      ← frameProjection_norm_sq _ ho]
    rfl
  simp_rw [hpoint, sum_sub_distrib]
  rw [projected_trial_norm_sum hψ D hζ]
  norm_num [Trit]
  ring

end

end AME113Results.ParentProjectedNorm
