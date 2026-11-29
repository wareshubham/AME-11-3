import AME113Results.BorderRankLimits
import AME113Results.ProductRank

namespace AME113Results
set_option maxHeartbeats 1500000

open Finset Filter OpenQuantumProblem35
open scoped BigOperators InnerProductSpace Topology

private theorem factor_functional_continuous {n : ℕ} (c : LocalFactors n 3) (i : Fin n) :
    Continuous (fun w : LocalFactors n 3 => factorFunctional (c i) (w i)) := by
  unfold factorFunctional
  fun_prop

/-- Two limiting product rays in a convergent family of flattening
images remain distinct when the approximating rays are distinct and
the limiting image has radial product fibres. -/
theorem limit_product_rays_distinct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (A : ℕ → E →L[ℂ] StateVector n 3) (B : E →L[ℂ] StateVector n 3)
    (hA : Tendsto A atTop (nhds B)) (hclosed : IsClosed (Set.range B))
    (δ : ℝ) (hδ : 0 < δ) (hB : ∀ x, δ*‖x‖ ≤ ‖B x‖)
    (a b : ℕ → LocalFactors n 3) (v w : LocalFactors n 3)
    (ha : Tendsto a atTop (nhds v)) (hb : Tendsto b atTop (nhds w))
    (hv : UnitLocalFactors v) (hw : UnitLocalFactors w)
    (hmem : ∀ᶠ m in atTop, productState (a m) ∈ Set.range (A m) ∧
      productState (b m) ∈ Set.range (A m))
    (hdistinct : ∀ᶠ m in atTop, ¬∃ t : ℂ, productState (b m) = t • productState (a m))
    (hslice : ∀ z : Coefficients n 3, mkStateVector z ∈ Set.range B →
      ∀ i, ∃ α : ℂ, ∀ s, productSlice (fun j t => star (v j t)) i s z = α*v i s) :
    ¬∃ α : ℂ, productState w = α • productState v := by
  classical
  rintro ⟨α, hr⟩
  let c : LocalFactors n 3 := fun j t => star (v j t)
  have hc (i : Fin n) : factorFunctional (c i) (v i) = 1 := by
    change factorFunctional (fun s => star (v i s)) (v i) = 1
    rw [conjugate_factorFunctional, hv, Complex.ofReal_one]
  have hcv (i : Fin n) : factorFunctional (c i) (v i) ≠ 0 := by rw [hc]; norm_num
  have hbase : factorChart c v = v := by funext i s; simp [factorChart, hc]
  have ⟨hcw, hchart⟩ := factorChart_eq_of_product_ray v w hv hw α hr
  have hal : Tendsto (factorChart c ∘ a) atTop (nhds v) := by
    simpa only [hbase] using (factorChart_continuousAt c v hcv).tendsto.comp ha
  have hbl : Tendsto (factorChart c ∘ b) atTop (nhds v) := by
    have hchart' : factorChart c w = v := hchart
    simpa only [hchart'] using (factorChart_continuousAt c w hcw).tendsto.comp hb
  have hna : ∀ᶠ m in atTop, ∀ i, factorFunctional (c i) (a m i) ≠ 0 := by
    rw [eventually_all]
    intro i
    exact ((factor_functional_continuous c i).tendsto v |>.comp ha).eventually_ne (hcv i)
  have hnb : ∀ᶠ m in atTop, ∀ i, factorFunctional (c i) (b m i) ≠ 0 := by
    rw [eventually_all]
    intro i
    exact ((factor_functional_continuous c i).tendsto w |>.comp hb).eventually_ne (hcw i)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hna.and (hnb.and (hmem.and hdistinct)))
  let sh (m : ℕ) := m+N
  have hsh : Tendsto sh atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact eventually_atTop.mpr ⟨k, fun m hm => by dsimp [sh]; omega⟩
  let U := factorChart c ∘ a ∘ sh
  let V := factorChart c ∘ b ∘ sh
  have hU : Tendsto U atTop (nhds v) := hal.comp hsh
  have hV : Tendsto V atTop (nhds v) := hbl.comp hsh
  have hparts (m : ℕ) := hN (sh m) (Nat.le_add_left N m)
  have hUn (m : ℕ) (i : Fin n) : factorFunctional (c i) (U m i) = 1 :=
    factorChart_functional c (a (sh m)) (hparts m).1 i
  have hVn (m : ℕ) (i : Fin n) : factorFunctional (c i) (V m i) = 1 :=
    factorChart_functional c (b (sh m)) (hparts m).2.1 i
  have hUm (m : ℕ) : productState (U m) ∈ Set.range (A (sh m)) := by
    change productState (factorChart c (a (sh m))) ∈ _
    rw [productState_factorChart]
    obtain ⟨x, hx⟩ := (hparts m).2.2.1.1
    exact ⟨_ • x, (A (sh m)).map_smul _ x ▸ congrArg (_ • ·) hx⟩
  have hVm (m : ℕ) : productState (V m) ∈ Set.range (A (sh m)) := by
    change productState (factorChart c (b (sh m))) ∈ _
    rw [productState_factorChart]
    obtain ⟨x, hx⟩ := (hparts m).2.2.1.2
    exact ⟨_ • x, (A (sh m)).map_smul _ x ▸ congrArg (_ • ·) hx⟩
  have hne (m : ℕ) : U m ≠ V m := by
    intro he
    have hh := congrArg productState he
    change productState (factorChart c (a (sh m))) = productState (factorChart c (b (sh m))) at hh
    rw [productState_factorChart, productState_factorChart] at hh
    let f := ∏ i, (factorFunctional (c i) (a (sh m) i))⁻¹
    let g := ∏ i, (factorFunctional (c i) (b (sh m) i))⁻¹
    have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => inv_ne_zero ((hparts m).2.1 i)
    have hs := congrArg (g⁻¹ • ·) hh
    change g⁻¹ • (f • productState (a (sh m))) =
      g⁻¹ • (g • productState (b (sh m))) at hs
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hg, one_smul] at hs
    exact (hparts m).2.2.2 ⟨g⁻¹*f, hs.symm⟩
  let dseq (m : ℕ) := ‖U m-V m‖⁻¹ • (U m-V m)
  have hdNorm (m : ℕ) : ‖dseq m‖ = 1 := by
    change ‖‖U m-V m‖⁻¹ • (U m-V m)‖ = _
    have hh : 0 < ‖U m-V m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne m))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), inv_mul_cancel₀ hh.ne']
  have hdMem (m : ℕ) : dseq m ∈ Metric.closedBall (0 : LocalFactors n 3) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hdNorm]
  obtain ⟨d, _, η, hη, hd⟩ := (isCompact_closedBall (0 : LocalFactors n 3) 1).tendsto_subseq hdMem
  have hηt := hη.tendsto_atTop
  let Φ : Coefficients n 3 →L[ℂ] StateVector n 3 :=
    (WithLp.linearEquiv 2 ℂ (Coefficients n 3)).symm.toLinearMap.toContinuousLinearMap
  exact no_coalescing_product_chart Φ (A ∘ sh ∘ η) B (hA.comp (hsh.comp hηt)) hclosed
    δ hδ hB (U ∘ η) (V ∘ η) c v d (hU.comp hηt) (hV.comp hηt)
    (fun m => hne (η m)) hd hc (fun m => hUn (η m)) (fun m => hVn (η m))
    (fun m => hUm (η m)) (fun m => hVm (η m)) hslice

end AME113Results
