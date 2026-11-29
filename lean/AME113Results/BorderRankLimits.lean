import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith

/-! The stability of flattening images used in the border-rank limit argument. -/

namespace AME113Results

open Filter

/-- If flattenings converge in operator norm to a bounded-below map with
closed range, a limit of vectors in their images lies in the limiting image. -/
theorem limit_mem_range_of_bounded_below {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F]
    (A : ℕ → E →L[ℂ] F) (B : E →L[ℂ] F)
    (hA : Tendsto A atTop (nhds B)) (hclosed : IsClosed (Set.range B))
    (δ : ℝ) (hδ : 0 < δ) (hB : ∀ x, δ * ‖x‖ ≤ ‖B x‖)
    (y : ℕ → F) (z : F) (hy : Tendsto y atTop (nhds z))
    (hr : ∀ n, y n ∈ Set.range (A n)) : z ∈ Set.range B := by
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let C : ℝ := 2 * (‖z‖+1)/δ
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (by norm_num) (by linarith [norm_nonneg z])) hδ
  let η := min (δ/2) (ε/(2*C))
  have hη : 0 < η := lt_min (by linarith) (div_pos hε (by linarith))
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hA η hη
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hy (min 1 (ε/2))
    (lt_min (by norm_num) (by linarith))
  let n := max n₀ n₁
  obtain ⟨x, hx⟩ := hr n
  have hAn : ‖B - A n‖ < η := by
    have h := hn₀ n (le_max_left _ _)
    rw [dist_eq_norm, norm_sub_rev] at h
    exact h
  have hyn : ‖z - y n‖ < min 1 (ε/2) := by
    have h := hn₁ n (le_max_right _ _)
    rw [dist_eq_norm, norm_sub_rev] at h
    exact h
  have hAn₁ : ‖B - A n‖ ≤ δ/2 := hAn.le.trans (min_le_left _ _)
  have hy₁ : ‖y n‖ ≤ ‖z‖ + 1 := by
    calc
      ‖y n‖ = ‖z + (y n - z)‖ := by rw [add_comm z, sub_add_cancel]
      _ ≤ ‖z‖ + ‖y n - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 := by
        rw [norm_sub_rev]
        linarith [hyn.trans_le (min_le_left _ _)]
  have hdecomp : B x = y n + (B - A n) x := by simp [← hx]
  have hop := (B - A n).le_opNorm x
  have hbnd : δ * ‖x‖ ≤ ‖z‖ + 1 + (δ/2) * ‖x‖ := by
    calc
      δ * ‖x‖ ≤ ‖B x‖ := hB x
      _ ≤ ‖y n‖ + ‖(B - A n) x‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ ≤ _ := add_le_add hy₁ (hop.trans (mul_le_mul_of_nonneg_right hAn₁ (norm_nonneg _)))
  have hxC : ‖x‖ ≤ C := by
    dsimp [C]
    apply (le_div_iff₀ hδ).mpr
    nlinarith
  have hAn₂ : ‖B - A n‖ ≤ ε/(2*C) := hAn.le.trans (min_le_right _ _)
  have hdelta : ‖(B - A n) x‖ ≤ ε/2 := by
    calc
      ‖(B - A n) x‖ ≤ ‖B - A n‖ * ‖x‖ := hop
      _ ≤ (ε/(2*C)) * C :=
        mul_le_mul hAn₂ hxC (norm_nonneg _) (by positivity)
      _ = ε/2 := by field_simp
  refine ⟨B x, ⟨x, rfl⟩, ?_⟩
  rw [dist_eq_norm, hdecomp]
  calc
    ‖z - (y n + (B - A n) x)‖ = ‖(z - y n) - (B - A n) x‖ := by rw [sub_add_eq_sub_sub]
    _ ≤ ‖z - y n‖ + ‖(B - A n) x‖ := norm_sub_le _ _
    _ < ε := by linarith [hyn.trans_le (min_le_right _ _)]

end AME113Results
