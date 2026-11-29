import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

namespace AME113Results

open Finset
open scoped BigOperators InnerProductSpace

/-- A unit vector accounts for the entire projected fibre when the two
sums of squared overlaps are equal. -/
theorem radial_orthogonal_projections {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype I] (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    (v : W) (hv : ‖v‖ = 1) (f : I → H)
    (htrace : (∑ i, ‖W.orthogonalProjectionOnto (f i)‖^2) =
      ∑ i, ‖⟪(v : H), f i⟫_ℂ‖^2) :
    ∀ i, W.orthogonalProjectionOnto (f i) = ⟪(v : H), f i⟫_ℂ • v := by
  let r (i : I) := W.orthogonalProjectionOnto (f i) - ⟪(v : H), f i⟫_ℂ • v
  have he (i : I) : ‖W.orthogonalProjectionOnto (f i)‖^2 =
      ‖r i‖^2 + ‖⟪(v : H), f i⟫_ℂ‖^2 := by

    have horth : ⟪v, r i⟫_ℂ = 0 := by
      simp [r, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    have horth' : ⟪⟪(v : H), f i⟫_ℂ • v, r i⟫_ℂ = 0 := by
      simp [inner_smul_left, horth]
    have hsplit : (⟪(v : H), f i⟫_ℂ • v) + r i = W.orthogonalProjectionOnto (f i) := by
      dsimp [r]
      rw [add_comm, sub_add_cancel]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth'
    rw [hsplit, norm_smul, hv, mul_one, add_comm] at h
    simpa only [pow_two] using h
  have hsum : ∑ i, ‖r i‖^2 = 0 := by
    simp_rw [he, sum_add_distrib] at htrace
    linarith
  intro i
  have hzero (i : I) : ‖r i‖^2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum i (mem_univ i)
  have hnorm : ‖r i‖ = 0 := by nlinarith [hzero i]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

theorem radial_fibre_inner {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype I] (W : Submodule ℂ H) [W.HasOrthogonalProjection]
    (v : W) (hv : ‖v‖ = 1) (f : I → H)
    (htrace : (∑ i, ‖W.orthogonalProjectionOnto (f i)‖^2) =
      ∑ i, ‖⟪(v : H), f i⟫_ℂ‖^2) (w : W) (i : I) :
    ⟪f i, (w : H)⟫_ℂ = ⟪f i, (v : H)⟫_ℂ * ⟪v, w⟫_ℂ := by
  rw [← W.inner_orthogonalProjectionOnto_eq_of_mem_right w (f i),
    radial_orthogonal_projections W v hv f htrace i, inner_smul_left, inner_conj_symm]

end AME113Results
