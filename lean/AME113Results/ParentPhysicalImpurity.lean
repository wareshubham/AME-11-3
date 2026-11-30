import AME113Results.ParentBornMeasurement
import AME113Results.ParentSortedImpurity
import AME113Results.ParentSectorImpurity

/-! Strict one-site impurity of every actual physical ground sector. -/

namespace AME113Results.ParentPhysicalImpurity

open OpenQuantumProblem35 Finset AS ParentSectorAlgebra ParentSectorMarginals
  ParentHamiltonianPhysical ParentSectorRank ParentSectorImpurity
  ParentBornMeasurement ParentOneSiteSpectrum ParentClassicalMisses
open scoped BigOperators

noncomputable section

theorem high_rank_sector_impurity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (hr : 7 ≤ sectorRank hψ D j) :
    (922/245 : ℝ) < sectorImpurity hψ D j := by
  let α := normalizedSector hψ D j
  have hα : IsNormalized α := normalizedSector_normalized hψ D j
  have hm := miss_constraints
    (bornWeight (eigenbasisState α)) (bornWeight_nonneg _)
    (bornWeight_sum _ (eigenbasisState_normalized α hα))
    (measurementMiss (hitValue α)) (sector_five_hit_bound hψ D j hr)
  simp only [eigenbasis_missProbability α hα] at hm
  exact ParentSortedImpurity.strict_impurity_of_subsets (oneMissRate α)
    (fun i => 1-purity {i} α) (oneMissRate_nonneg α hα) hm.1 hm.2
    (oneImpurity_linear α hα) (oneImpurity_quadratic α hα)

/-- The strict impurity estimate has no additional quantum or sector hypotheses. -/
theorem physical_sector_impurity_strict {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    (922/245 : ℝ) < sectorImpurity hψ D j := by
  have hr := sector_rank_at_least_six hψ D j
  by_cases h6 : sectorRank hψ D j = 6
  · exact ParentPositiveGap.rank_six_impurity (rank_six_sector_impurity hψ D j h6)
  · exact high_rank_sector_impurity hψ D j (by omega)

def sectorWeight {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) : ℝ := (sectorRank hψ D j : ℝ)/243

theorem sectorWeight_pos {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) : 0 < sectorWeight hψ D j := by
  unfold sectorWeight
  apply div_pos
  · exact_mod_cast sectorRank_pos hψ D j
  · norm_num

theorem sectorWeight_sum {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    ∑ j : Sector hψ D, sectorWeight hψ D j = 1 := by
  unfold sectorWeight
  rw [← sum_div, ← Nat.cast_sum, sum_sectorRank]
  norm_num

def averageSectorImpurity {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) : ℝ :=
  ∑ j : Sector hψ D, sectorWeight hψ D j * sectorImpurity hψ D j

theorem averageSectorImpurity_strict {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) : (922/245 : ℝ) < averageSectorImpurity hψ D := by
  have hex : ∃ j : Sector hψ D, j ∈ (univ : Finset (Sector hψ D)) := by
    by_contra hn
    have he : (univ : Finset (Sector hψ D)) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (by simpa only [not_exists] using hn)
    have h := sectorWeight_sum hψ D
    rw [he, sum_empty] at h
    norm_num at h
  obtain ⟨j,hj⟩ := hex
  have h := sum_lt_sum (s := (univ : Finset (Sector hψ D)))
    (f := fun j => sectorWeight hψ D j*(922/245 : ℝ))
    (g := fun j => sectorWeight hψ D j*sectorImpurity hψ D j)
    (fun i _ => (mul_lt_mul_of_pos_left (physical_sector_impurity_strict hψ D i)
      (sectorWeight_pos hψ D i)).le)
    ⟨j,hj,mul_lt_mul_of_pos_left (physical_sector_impurity_strict hψ D j)
      (sectorWeight_pos hψ D j)⟩
  simpa only [← sum_mul, sectorWeight_sum, one_mul, averageSectorImpurity] using h

end

end AME113Results.ParentPhysicalImpurity
