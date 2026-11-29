import AME113Results.ProductTangents
import AME113Results.RadialProjection
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace AME113Results

open Finset
open scoped BigOperators InnerProductSpace

private abbrev TensorSpace (n q : ℕ) := EuclideanSpace ℂ (Fin n → Fin q)

noncomputable def productState {n q : ℕ} (v : LocalFactors n q) : TensorSpace n q :=
  WithLp.toLp 2 (productCoefficients v)

/-- The product of the fixed factors at the other sites with a basis vector at site i. -/
noncomputable def productFibreVector {n q : ℕ} (v : LocalFactors n q) (i : Fin n) (s : Fin q) :
    TensorSpace n q :=
  WithLp.toLp 2 fun x => if x i = s then ∏ j ∈ univ.erase i, v j (x j) else 0

private theorem inner_fibre_eq_slice {n q : ℕ} (v : LocalFactors n q) (i : Fin n) (s : Fin q)
    (w : TensorSpace n q) :
    ⟪productFibreVector v i s, w⟫_ℂ =
      productSlice (fun j t => star (v j t)) i s w.ofLp := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro x _
  change ⟪(if x i = s then ∏ j ∈ univ.erase i, v j (x j) else 0), w x⟫_ℂ =
    (if x i = s then ∏ j ∈ univ.erase i, star (v j (x j)) else 0) * w x
  rw [RCLike.inner_apply']
  split_ifs <;> simp

theorem conjugate_factorFunctional {q : ℕ} (v : Fin q → ℂ) :
    factorFunctional (fun s => star (v s)) v = (∑ s, ‖v s‖^2 : ℝ) := by
  simp only [factorFunctional, Complex.ofReal_sum, Complex.ofReal_pow]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj']

theorem productState_norm {n q : ℕ} (v : LocalFactors n q)
    (hv : ∀ i, ∑ s, ‖v i s‖^2 = 1) : ‖productState v‖ = 1 := by
  have h : ‖productState v‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ x : Fin n → Fin q, ‖∏ i, v i (x i)‖^2) = 1
    simp_rw [norm_prod, ← prod_pow]
    rw [← Fintype.prod_sum (fun i (s : Fin q) => ‖v i s‖^2)]
    simp [hv]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using h)

/-- A product vector in a subspace with unit projected fibre trace has
radial slices for all vectors of that subspace. -/
theorem has_radial_product_fibres {n q : ℕ} (W : Submodule ℂ (TensorSpace n q))
    [W.HasOrthogonalProjection] (v : LocalFactors n q) (hv : ∀ i, ∑ s, ‖v i s‖^2 = 1)
    (hprod : productState v ∈ W)
    (htrace : ∀ i, (∑ s, ‖W.orthogonalProjectionOnto (productFibreVector v i s)‖^2) = 1)
    (w : W) (i : Fin n) :
    ∃ α : ℂ, ∀ s, productSlice (fun j t => star (v j t)) i s (w : TensorSpace n q).ofLp =
      α * v i s := by
  let v' : W := ⟨productState v, hprod⟩
  have hun : ‖v'‖ = 1 := productState_norm v hv
  have he (s : Fin q) : ⟪productFibreVector v i s, (v' : TensorSpace n q)⟫_ℂ = v i s := by
    rw [inner_fibre_eq_slice]
    change productSlice (fun j t => star (v j t)) i s (productCoefficients v) = _
    rw [productSlice_productCoefficients]
    simp only [conjugate_factorFunctional, hv, Complex.ofReal_one, prod_const_one, one_mul]
  have htrace' : (∑ s, ‖W.orthogonalProjectionOnto (productFibreVector v i s)‖^2) =
      ∑ s, ‖⟪(v' : TensorSpace n q), productFibreVector v i s⟫_ℂ‖^2 := by
    rw [htrace]
    have hnorm (s : Fin q) :
        ‖⟪(v' : TensorSpace n q), productFibreVector v i s⟫_ℂ‖ = ‖v i s‖ := by
      rw [← inner_conj_symm, ← Complex.star_def, norm_star, he]
    simp only [hnorm, hv]
  refine ⟨⟪v', w⟫_ℂ, fun s => ?_⟩
  rw [← inner_fibre_eq_slice, radial_fibre_inner W v' hun _ htrace' w s, he, mul_comm]

/-- The inner product of product tensors factors into the local overlaps. -/
theorem productState_inner {n q : ℕ} (v w : LocalFactors n q) :
    ⟪productState v, productState w⟫_ℂ =
      ∏ i, factorFunctional (fun s => star (v i s)) (w i) := by
  rw [PiLp.inner_apply]
  change (∑ x : Fin n → Fin q,
    ⟪∏ i, v i (x i), ∏ i, w i (x i)⟫_ℂ) = _
  simp_rw [RCLike.inner_apply', map_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (s : Fin q) => (starRingEnd ℂ) (v i s) * w i s)]
  rfl

/-- Normalize the factors by the chosen linear functionals on the product chart. -/
noncomputable def factorChart {n q : ℕ} (c w : LocalFactors n q) : LocalFactors n q :=
  fun i s => (factorFunctional (c i) (w i))⁻¹ * w i s

theorem factorChart_continuousAt {n q : ℕ} (c w : LocalFactors n q)
    (hw : ∀ i, factorFunctional (c i) (w i) ≠ 0) : ContinuousAt (factorChart c) w := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro s
  have h : Continuous (fun x : LocalFactors n q => factorFunctional (c i) (x i)) := by
    unfold factorFunctional
    fun_prop
  have hs : Continuous (fun y : LocalFactors n q => y i s) :=
    (continuous_apply s).comp (continuous_apply i)
  exact (h.continuousAt.inv₀ (hw i)).mul hs.continuousAt

theorem factorChart_functional {n q : ℕ} (c w : LocalFactors n q)
    (hw : ∀ i, factorFunctional (c i) (w i) ≠ 0) (i : Fin n) :
    factorFunctional (c i) (factorChart c w i) = 1 := by
  have h : factorFunctional (c i) (factorChart c w i) =
      (factorFunctional (c i) (w i))⁻¹ * factorFunctional (c i) (w i) := by
    unfold factorFunctional
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by unfold factorChart factorFunctional; ring
  rw [h, inv_mul_cancel₀ (hw i)]

theorem productState_factorChart {n q : ℕ} (c w : LocalFactors n q) :
    productState (factorChart c w) =
      (∏ i, (factorFunctional (c i) (w i))⁻¹) • productState w := by
  apply PiLp.ext
  intro x
  change (∏ i, (factorFunctional (c i) (w i))⁻¹ * w i (x i)) =
    (∏ i, (factorFunctional (c i) (w i))⁻¹) * ∏ i, w i (x i)
  rw [prod_mul_distrib]

/-- Equal rays represented by unit factors have the same normalized chart. -/
theorem factorChart_eq_of_product_ray {n q : ℕ} (v w : LocalFactors n q)
    (hv : ∀ i, ∑ s, ‖v i s‖^2 = 1) (hw : ∀ i, ∑ s, ‖w i s‖^2 = 1)
    (α : ℂ) (hr : productState w = α • productState v) :
    let c : LocalFactors n q := fun i s => star (v i s)
    (∀ i, factorFunctional (c i) (w i) ≠ 0) ∧ factorChart c w = v := by
  classical
  dsimp
  let c : LocalFactors n q := fun i s => star (v i s)
  let p (i : Fin n) := factorFunctional (c i) (w i)
  have hα : α ≠ 0 := by
    intro hz
    have h := productState_norm w hw
    rw [hr, hz, zero_smul, norm_zero] at h
    norm_num at h
  have hp : (∏ i, p i) = α := by
    rw [show (∏ i, p i) = ⟪productState v, productState w⟫_ℂ from
      (productState_inner v w).symm, hr, inner_smul_right,
      inner_self_eq_norm_sq_to_K, productState_norm v hv]
    norm_num
  have hP : (∏ i, p i) ≠ 0 := hp ▸ hα
  have hn (i : Fin n) : p i ≠ 0 := by
    intro h
    exact hP (prod_eq_zero (mem_univ _) h)
  refine ⟨hn, ?_⟩
  funext i s
  have hv' (j : Fin n) : factorFunctional (c j) (v j) = 1 := by
    exact (conjugate_factorFunctional (v j)).trans (by rw [hv, Complex.ofReal_one])
  have hr' : productCoefficients w = α • productCoefficients v :=
    congrArg (fun x : TensorSpace n q => x.ofLp) hr
  have h := congrArg (productSlice c i s) hr'
  rw [map_smul, productSlice_productCoefficients, productSlice_productCoefficients] at h
  simp only [hv', prod_const_one, one_mul, smul_eq_mul] at h
  change (∏ j ∈ univ.erase i, p j) * w i s = α * v i s at h
  have hh := prod_erase_mul univ p (mem_univ i)
  rw [hp] at hh
  have hrest : (∏ j ∈ univ.erase i, p j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hn j
  have hwi : w i s = p i * v i s := by
    apply mul_left_cancel₀ hrest
    rw [h, ← mul_assoc, hh]
  change (p i)⁻¹ * w i s = v i s
  rw [hwi, ← mul_assoc, inv_mul_cancel₀ (hn i), one_mul]

end AME113Results
