import AME113Results.ParentSectorRank

/-! The total one-site impurity of the actual normalized physical sectors. -/

namespace AME113Results.ParentSectorImpurity

open OpenQuantumProblem35 Finset AS ParentSectorAlgebra ParentSectorMarginals
  ParentHamiltonianPhysical ParentSectorShadowWords ParentSectorRank
  ParentPartialTrace ParentCardinalAverages
open scoped BigOperators

noncomputable section

def sectorImpurity {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) : ℝ :=
  ∑ i : Fin 11, (1 - purity {i} (normalizedSector hψ D j))

theorem layerMean_one (f : Sites → ℝ) :
    layerMean f 1 = (∑ i : Fin 11, f {i}) / 11 := by
  simp [layerMean, powersetCard_one]

theorem normalizedSector_purity_scale {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Sites) :
    purity S (normalizedSector hψ D j) =
      (243 / (sectorRank hψ D j : ℝ))^2 * purity S (sectorVector hψ D j).val := by
  change purity S ((sectorScale hψ D j : ℂ) • (sectorVector hψ D j).val) = _
  rw [purity_smul]
  congr 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    |sectorScale hψ D j|^4 = (|sectorScale hψ D j|^2)^2 := by ring
    _ = (sectorScale hψ D j ^ 2)^2 := by rw [sq_abs]
    _ = _ := by rw [sectorScale_sq]

theorem sectorImpurity_eq_mean {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    sectorImpurity hψ D j =
      11 - 11 * (243 / (sectorRank hψ D j : ℝ))^2 * selfMean hψ D j 1 := by
  unfold sectorImpurity
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1
  calc
    (∑ i : Fin 11, purity {i} (normalizedSector hψ D j)) =
        11 * layerMean (fun S => purity S (normalizedSector hψ D j)) 1 := by
      rw [layerMean_one]
      ring
    _ = 11 * ((243 / (sectorRank hψ D j : ℝ))^2 * selfMean hψ D j 1) := by
      rw [layerMean_congr _ _ (fun S _ => normalizedSector_purity_scale hψ D j S),
        layerMean_smul]
      rfl
    _ = _ := by ring

/-- The rank-six impurity estimate follows from actual shadow probabilities. -/
theorem rank_six_sector_impurity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (hr : sectorRank hψ D j = 6) :
    (110/23 : ℝ) ≤ sectorImpurity hψ D j := by
  have h := sector_rank_six_mean_bound hψ D j hr
  rw [sectorImpurity_eq_mean, hr]
  norm_num at h ⊢
  linarith

end

end AME113Results.ParentSectorImpurity
