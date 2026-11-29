import AME113Results.ProductLimits
import AME113Results.ProductStateOverlap

namespace AME113Results

open Finset Filter OpenQuantumProblem35
open scoped BigOperators InnerProductSpace Topology

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem limit_mem_range_eventually {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    (A : ℕ → E →L[ℂ] F) (B : E →L[ℂ] F)
    (hA : Tendsto A atTop (nhds B)) (hclosed : IsClosed (Set.range B))
    (hB : ∀ x, ‖x‖ = ‖B x‖)
    (y : ℕ → F) (z : F) (hy : Tendsto y atTop (nhds z))
    (hr : ∀ᶠ n in atTop, y n ∈ Set.range (A n)) : z ∈ Set.range B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  let shift (n : ℕ) := n+N
  have hs : Tendsto shift atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact eventually_atTop.mpr ⟨k, fun m hm => by dsimp [shift]; omega⟩
  exact limit_mem_range_of_bounded_below (A ∘ shift) B (hA.comp hs) hclosed 1 one_pos
    (fun x => by rw [one_mul, hB]) (y ∘ shift) z (hy.comp hs)
    (fun n => hN (shift n) (Nat.le_add_left N n))

private noncomputable def synthesize {r n : ℕ} (w : Fin r → StateVector n 3) :
    EuclideanSpace ℂ (Fin r) →L[ℂ] StateVector n 3 :=
  ({ toFun := fun a => ∑ j, a.ofLp j • w j
     map_add' a b := by
       simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, sum_add_distrib]
     map_smul' c a := by
       simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
         mul_smul, smul_sum] } :
   EuclideanSpace ℂ (Fin r) →ₗ[ℂ] StateVector n 3).toContinuousLinearMap

private theorem synthesize_apply {r n : ℕ} (w : Fin r → StateVector n 3)
    (a : EuclideanSpace ℂ (Fin r)) : synthesize w a = ∑ j, a.ofLp j • w j := rfl

private theorem synthesize_continuous {r n : ℕ} :
    Continuous (fun w : Fin r → StateVector n 3 => synthesize w) := by
  let F : (Fin r → StateVector n 3) →ₗ[ℂ] (EuclideanSpace ℂ (Fin r) →L[ℂ] StateVector n 3) :=
    { toFun := synthesize
      map_add' a b := by
        ext u : 1
        simp [synthesize_apply, smul_add, sum_add_distrib]
      map_smul' c a := by
        ext u : 1
        simp only [synthesize_apply, Pi.smul_apply, RingHom.id_apply,
          smul_apply, smul_sum, smul_smul]
        exact sum_congr rfl fun j _ => by rw [mul_comm (u.ofLp j)] }
  exact F.continuous_of_finiteDimensional

private theorem synthesize_norm {r n : ℕ} {w : Fin r → StateVector n 3}
    (hw : Orthonormal ℂ w) (a : EuclideanSpace ℂ (Fin r)) : ‖synthesize w a‖ = ‖a‖ := by
  let L := (synthesize w).toLinearMap.isometryOfInner fun u v => by
    change ⟪synthesize w u, synthesize w v⟫_ℂ = _
    rw [synthesize_apply, synthesize_apply, hw.inner_sum, PiLp.inner_apply]
    exact sum_congr rfl fun _ _ => (RCLike.inner_apply' _ _).symm
  exact L.norm_map a

private theorem productState_continuous {n : ℕ} :
    Continuous (productState : LocalFactors n 3 → StateVector n 3) :=
  (PiLp.continuous_toLp 2 (fun _ : Config n 3 => ℂ)).comp productCoefficients_continuous

private theorem independent_rays {r n : ℕ} (w : Fin r → StateVector n 3)
    (h : LinearIndependent ℂ w) {j k : Fin r} (hne : j ≠ k) :
    ¬∃ α : ℂ, w k = α • w j := by
  rintro ⟨α,hα⟩
  apply h.notMem_span_image (s := {j}) (by simpa using hne.symm)
  rw [Set.image_singleton, hα]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- An eleven-qutrit AME state has unrestricted complex border rank at least
244. The approximating product factors and coefficients are arbitrary. -/
theorem ame_not_complex_border_rank_at_most_243 {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    ¬ HasComplexBorderRankAtMost ψ 243 := by
  classical
  rintro ⟨x, hx, hr⟩
  choose c v hu he using fun m => (hr m).unit_decomposition
  obtain ⟨vlim, hvlim, η, hη, hv⟩ := unit_product_factors_subseq v hu
  let π : Equiv.Perm (Fin 11) := Equiv.refl _
  let A (m : ℕ) := ameFlattening (x (η m)) π
  let B := ameFlattening ψ π
  have hx' := hx.comp hη.tendsto_atTop
  have hA : Tendsto A atTop (nhds B) := (ameFlattening_continuous π).tendsto ψ |>.comp hx'
  have hB (u : StateVector 5 3) : ‖u‖ = ‖B u‖ :=
    ((ameFlatteningIsometry hψ π).norm_map u).symm
  have hclosed : IsClosed (Set.range B) := B.toLinearMap.range.closed_of_finiteDimensional
  have hAinj : ∀ᶠ m in atTop, Function.Injective (A m) := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hA 1 one_pos
    apply eventually_atTop.mpr
    refine ⟨N, fun m hm => ?_⟩
    apply injective_of_norm_sub_lt (A m) B 1 (fun u => by rw [one_mul, hB])
    have h := hN m hm
    rwa [dist_eq_norm, norm_sub_rev] at h
  let a (m : ℕ) (j : Fin 243) := cutRight (v (η m) j) π
  let b (j : Fin 243) := cutRight (vlim j) π
  have hb (j : Fin 243) : UnitLocalFactors (b j) := fun i => hvlim j _
  have ha (j : Fin 243) : Tendsto (fun m => a m j) atTop (nhds (b j)) :=
    (cutRight_continuous π).tendsto _ |>.comp ((continuous_apply j).tendsto _ |>.comp hv)
  have hpieces : ∀ᶠ m in atTop,
      (∀ j, productState (a m j) ∈ Set.range (A m)) ∧
        LinearIndependent ℂ (fun j => productState (a m j)) := by
    filter_upwards [hAinj] with m hm
    exact product_factors_span_of_injective_flattening (x (η m)) π (c (η m)) (v (η m)) (he _) hm
  have hbmem (j : Fin 243) : productState (b j) ∈ Set.range B := by
    apply limit_mem_range_eventually A B hA hclosed hB (fun m => productState (a m j))
      (productState (b j)) ((productState_continuous.tendsto _).comp (ha j))
    exact hpieces.mono fun _ h => h.1 j
  have hradial (j : Fin 243) (z : Coefficients 6 3) (hz : mkStateVector z ∈ Set.range B) :
      ∀ i, ∃ α : ℂ, ∀ s, productSlice (fun k t => star (b j k t)) i s z = α*b j i s := by
    intro i
    exact ameFlattening_radial hψ π (b j) (hb j) (hbmem j) ⟨mkStateVector z, hz⟩ i
  let w (j : Fin 243) := productState (vlim j)
  have horth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro j k
    by_cases hjk : j = k
    · subst k
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
      change (‖productState (vlim j)‖ : ℂ)^2 = 1
      rw [productState_norm (vlim j) (hvlim j)]
      norm_num
    · rw [if_neg hjk]
      have hne := limit_product_rays_distinct A B hA hclosed 1 one_pos
        (fun u => by rw [one_mul, hB]) (fun m => a m j) (fun m => a m k) (b j) (b k)
        (ha j) (ha k) (hb j) (hb k)
        (hpieces.mono fun _ h => ⟨h.1 j, h.1 k⟩)
        (hpieces.mono fun m h => independent_rays (fun i => productState (a m i)) h.2 hjk)
        (hradial j)
      have hchart (i : Fin 6) : factorFunctional (fun s => star (b j i s)) (b j i) = 1 := by
        rw [conjugate_factorFunctional, hb j i, Complex.ofReal_one]
      have hbne (i : Fin 6) : b k i ≠ 0 := by
        intro he
        have hh := hb k i
        rw [he] at hh
        simp at hh
      obtain ⟨i, _, _, hz, _⟩ := product_rays_two_zero_overlaps
        (fun i s => star (b j i s)) (b j) (b k) hchart hbne
        (hradial j (productCoefficients (b k)) (hbmem k))
        (fun ⟨α,hα⟩ => hne ⟨α, congrArg (WithLp.toLp 2) hα⟩)
      change ⟪productState (vlim j), productState (vlim k)⟫_ℂ = 0
      rw [productState_inner]
      exact prod_eq_zero (mem_univ (π.symm (rightIndex (by decide : 5 ≤ 11) i))) hz
  let W (m : ℕ) (j : Fin 243) := productState (v (η m) j)
  have hW : Tendsto W atTop (nhds w) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact (productState_continuous.tendsto _).comp ((continuous_apply j).tendsto _ |>.comp hv)
  let T (m : ℕ) := synthesize (W m)
  let S := synthesize w
  have hT : Tendsto T atTop (nhds S) := (synthesize_continuous.tendsto w).comp hW
  have hS (u : EuclideanSpace ℂ (Fin 243)) : ‖u‖ = ‖S u‖ := (synthesize_norm horth u).symm
  have hSclosed : IsClosed (Set.range S) := S.toLinearMap.range.closed_of_finiteDimensional
  have hTmem (m : ℕ) : x (η m) ∈ Set.range (T m) :=
    ⟨WithLp.toLp 2 (c (η m)), (he (η m)).symm⟩
  obtain ⟨u, hu⟩ := limit_mem_range_eventually T S hT hSclosed hS
    (x ∘ η) ψ hx' (Eventually.of_forall hTmem)
  have hcoords (j : Fin 243) : ⟪w j, ψ⟫_ℂ = u.ofLp j := by
    rw [← hu]
    change ⟪w j, synthesize w u⟫_ℂ = _
    rw [synthesize_apply, horth.inner_right_fintype]
  have hsum : (∑ j : Fin 243, ‖u.ofLp j‖^2) ≤ 243*(1/729 : ℝ) := by
    have hh := sum_le_sum (s := (univ : Finset (Fin 243)))
      (f := fun j => ‖u.ofLp j‖^2) (g := fun _ => (1/729 : ℝ)) fun j _ => by
        rw [← hcoords]
        exact ame_productState_overlap_le hψ (vlim j) (hvlim j)
    simpa using hh
  have hn : ‖u‖ = 1 := by rw [hS, hu]; exact hψ.1
  have hunit : (∑ j : Fin 243, ‖u.ofLp j‖^2) = 1 :=
    (EuclideanSpace.norm_sq_eq u).symm.trans (by rw [hn, one_pow])
  rw [hunit] at hsum
  norm_num at hsum

theorem HasProductRankAtMost.mono {n r s : ℕ} {ψ : StateVector n 3}
    (h : HasProductRankAtMost ψ r) (hrs : r ≤ s) : HasProductRankAtMost ψ s := by
  classical
  obtain ⟨c,v,h⟩ := h
  let c' (i : Fin s) := if hi : i.val < r then c ⟨i.val,hi⟩ else 0
  let v' (i : Fin s) := if hi : i.val < r then v ⟨i.val,hi⟩ else 0
  let e := Fin.castLEEmb hrs
  let J := (univ : Finset (Fin r)).map e
  have hJ (i : Fin s) : i ∈ J ↔ i.val < r := by
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.isLt
    · intro hi
      exact mem_map.mpr ⟨⟨i.val,hi⟩, mem_univ _, Fin.ext rfl⟩
  refine ⟨c',v',?_⟩
  calc
    ψ = ∑ i : Fin r, c i • mkStateVector (productCoefficients (v i)) := h
    _ = ∑ i ∈ J, c' i • mkStateVector (productCoefficients (v' i)) := by
      rw [sum_map]
      refine sum_congr rfl fun i _ => ?_
      have hi : (e i).val < r := i.isLt
      simp only [c', v', hi, dif_pos]
      rfl
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hl : ¬i.val < r := fun h => hi ((hJ i).mpr h)
      simp [c', hl]

theorem hasComplexBorderRankAtMost_iff_mem_closure {n r : ℕ} (ψ : StateVector n 3) :
    HasComplexBorderRankAtMost ψ r ↔ ψ ∈ closure {v : StateVector n 3 | HasProductRankAtMost v r} := by
  rw [mem_closure_iff_seq_limit]
  exact exists_congr fun _ => and_comm

/-- The complex border rank of an AME(11,3) state is at least 244. -/
theorem ame_complex_border_rank_ge_244 {ψ : StateVector 11 3} (hψ : IsAME ψ) {r : ℕ}
    (hr : HasComplexBorderRankAtMost ψ r) : 244 ≤ r := by
  by_contra! h
  have hle : r ≤ 243 := by omega
  obtain ⟨x,hx,hr⟩ := hr
  exact ame_not_complex_border_rank_at_most_243 hψ ⟨x,hx,fun n => (hr n).mono hle⟩

end AME113Results
