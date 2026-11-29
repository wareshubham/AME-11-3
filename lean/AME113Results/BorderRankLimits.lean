import AME113Results.ProductTangents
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

/-- A map close enough in operator norm to a bounded-below map is injective. -/
theorem injective_of_norm_sub_lt {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℂ E] [NormedSpace ℂ F] (A B : E →L[ℂ] F)
    (δ : ℝ) (hB : ∀ x, δ*‖x‖ ≤ ‖B x‖) (hA : ‖B-A‖ < δ) : Function.Injective A := by
  intro x y hxy
  apply sub_eq_zero.mp
  by_contra hneq
  have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr hneq
  have he : (B-A) (x-y) = B (x-y) := by simp [map_sub, hxy]
  have hle := (hB (x-y)).trans (he ▸ (B-A).le_opNorm (x-y))
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right hA hn)

/-- Distinct product rays in convergent flattening images cannot coalesce
in a normalized factor chart when all limiting slices are radial. -/
theorem no_coalescing_product_chart {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    {n q : ℕ} (Φ : Coefficients n q →L[ℂ] F)
    (A : ℕ → E →L[ℂ] F) (B : E →L[ℂ] F)
    (hA : Tendsto A atTop (nhds B)) (hclosed : IsClosed (Set.range B))
    (δ : ℝ) (hδ : 0 < δ) (hB : ∀ x, δ * ‖x‖ ≤ ‖B x‖)
    (a b : ℕ → LocalFactors n q) (c v d : LocalFactors n q)
    (hav : Tendsto a atTop (nhds v)) (hbv : Tendsto b atTop (nhds v)) (hne : ∀ m, a m ≠ b m)
    (hd : Tendsto (fun m => ‖a m-b m‖⁻¹ • (a m-b m)) atTop (nhds d))
    (hv : ∀ i, factorFunctional (c i) (v i) = 1)
    (ha : ∀ m i, factorFunctional (c i) (a m i) = 1)
    (hb : ∀ m i, factorFunctional (c i) (b m i) = 1)
    (hpa : ∀ m, Φ (productCoefficients (a m)) ∈ Set.range (A m))
    (hpb : ∀ m, Φ (productCoefficients (b m)) ∈ Set.range (A m))
    (hslice : ∀ z, Φ z ∈ Set.range B → ∀ i, ∃ α : ℂ, ∀ s, productSlice c i s z = α*v i s) :
    False := by
  let z (m : ℕ) := Φ (‖a m-b m‖⁻¹ • (productCoefficients (a m)-productCoefficients (b m)))
  have hz : Tendsto z atTop (nhds (Φ (productTangent v d))) :=
    (Φ.continuous.tendsto _).comp (product_secants_tendsto a b v d hav hbv hne hd)
  have hzr (m : ℕ) : z m ∈ Set.range (A m) := by
    obtain ⟨u, hu⟩ := hpa m
    obtain ⟨w, hw⟩ := hpb m
    let s := ((‖a m-b m‖⁻¹ : ℝ) : ℂ)
    have hsc : ‖a m-b m‖⁻¹ • (productCoefficients (a m)-productCoefficients (b m)) =
        s • (productCoefficients (a m)-productCoefficients (b m)) := by
      funext x
      simp only [s, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    refine ⟨s • (u-w), ?_⟩
    change A m (s • (u-w)) =
      Φ (‖a m-b m‖⁻¹ • (productCoefficients (a m)-productCoefficients (b m)))
    rw [map_smul, map_sub, hu, hw, hsc, map_smul, map_sub]
  have hr := limit_mem_range_of_bounded_below A B hA hclosed δ hδ hB z _ hz hzr
  let e (m : ℕ) := ‖a m-b m‖⁻¹ • (a m-b m)
  have hde (i : Fin n) : factorFunctional (c i) (d i) = 0 := by
    have hcont : Continuous (fun u : LocalFactors n q => factorFunctional (c i) (u i)) := by
      unfold factorFunctional
      fun_prop
    have ht := (hcont.tendsto d).comp hd
    have he (m : ℕ) : factorFunctional (c i) (e m i) = 0 := by
      have hs : factorFunctional (c i) (e m i) =
          ((‖a m-b m‖⁻¹ : ℝ) : ℂ) *
            (factorFunctional (c i) (a m i) - factorFunctional (c i) (b m i)) := by
        simp only [e, factorFunctional, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hs, ha, hb, sub_self, mul_zero]
    have ht0 : Tendsto (fun m => factorFunctional (c i) (e m i)) atTop (nhds (0 : ℂ)) := by
      simp only [he]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  have hd0 := transverse_variation_eq_zero c v d hv hde (hslice _ hr)
  have hnorm := continuous_norm.continuousAt.tendsto.comp hd
  have he (m : ℕ) : ‖e m‖ = 1 := by
    have hpos : 0 < ‖a m - b m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne m))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have ht1 : Tendsto (fun m => ‖e m‖) atTop (nhds (1 : ℝ)) := by
    simp only [he]
    exact tendsto_const_nhds
  have h := tendsto_nhds_unique hnorm ht1
  simp [hd0] at h

end AME113Results
