import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace AME113Results

open Finset Filter
open scoped BigOperators Asymptotics Topology

/-- A strict derivative gives the limiting direction of normalized secants. -/
theorem normalized_secants_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (f : E → F) (D : E →L[ℝ] F) {v : E} (hD : HasStrictFDerivAt f D v)
    (a b : ℕ → E) (d : E)
    (ha : Tendsto a atTop (nhds v)) (hb : Tendsto b atTop (nhds v))
    (hne : ∀ n, a n ≠ b n)
    (hd : Tendsto (fun n => ‖a n - b n‖⁻¹ • (a n-b n)) atTop (nhds d)) :
    Tendsto (fun n => ‖a n - b n‖⁻¹ • (f (a n)-f (b n))) atTop (nhds (D d)) := by
  let rem (n : ℕ) := f (a n) - f (b n) - D (a n-b n)
  have hs : rem =o[atTop] (fun n => a n-b n) :=
    (HasFDerivAtFilter.isLittleO hD).comp_tendsto (ha.prodMk_nhds hb)
  have he : Tendsto (fun n => ‖a n-b n‖⁻¹ • rem n) atTop (nhds 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.bound (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    have hpos : 0 < ‖a n - b n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))
    have hle := mul_le_mul_of_nonneg_left (hN n hn) (inv_nonneg.mpr hpos.le)
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have heq : ‖a n-b n‖⁻¹ * (ε/2 * ‖a n-b n‖) = ε/2 := by
      field_simp [hpos.ne']
    rw [heq] at hle
    exact hle.trans_lt (half_lt_self hε)
  have h := ((D.continuous.tendsto d).comp hd).add he
  rw [add_zero] at h
  convert h using 1
  funext n
  change ‖a n-b n‖⁻¹ • (f (a n)-f (b n)) =
    D (‖a n-b n‖⁻¹ • (a n-b n)) + ‖a n-b n‖⁻¹ • rem n
  rw [D.map_smul, ← smul_add]
  congr 1
  dsimp [rem]
  abel

abbrev LocalFactors (n q : ℕ) := Fin n → Fin q → ℂ
abbrev Coefficients (n q : ℕ) := (Fin n → Fin q) → ℂ

/-- The coefficient array of a product tensor, as a map of its factors. -/
noncomputable def productCoefficients {n q : ℕ} (v : LocalFactors n q) : Coefficients n q :=
  fun x => ∏ i, v i (x i)

private noncomputable def localCoordinate {n q : ℕ} (i : Fin n) (j : Fin q) :
    LocalFactors n q →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin q → ℂ) i)

/-- The sum of the one-factor variations of the product tensor. -/
noncomputable def productTangent {n q : ℕ} (v : LocalFactors n q) :
    LocalFactors n q →L[ℝ] Coefficients n q :=
  ContinuousLinearMap.pi fun x =>
    ∑ i : Fin n, (∏ j ∈ univ.erase i, v j (x j)) • localCoordinate i (x i)

theorem productTangent_apply {n q : ℕ} (v d : LocalFactors n q) (x : Fin n → Fin q) :
    productTangent v d x = ∑ i : Fin n, (∏ j ∈ univ.erase i, v j (x j)) * d i (x i) := by
  simp [productTangent, localCoordinate, smul_eq_mul]

theorem productCoefficients_hasStrictFDerivAt {n q : ℕ} (v : LocalFactors n q) :
    HasStrictFDerivAt productCoefficients (productTangent v) v := by
  apply hasStrictFDerivAt_pi.mpr
  intro x
  exact HasStrictFDerivAt.finsetProd fun i _ => (localCoordinate i (x i)).hasStrictFDerivAt

/-- For coalescing distinct product factors, the normalized tensor secant
converges to the corresponding sum of one-site variations. -/
theorem product_secants_tendsto {n q : ℕ} (a b : ℕ → LocalFactors n q) (v d : LocalFactors n q)
    (ha : Tendsto a atTop (nhds v)) (hb : Tendsto b atTop (nhds v)) (hne : ∀ m, a m ≠ b m)
    (hd : Tendsto (fun m => ‖a m-b m‖⁻¹ • (a m-b m)) atTop (nhds d)) :
    Tendsto (fun m => ‖a m-b m‖⁻¹ • (productCoefficients (a m)-productCoefficients (b m)))
      atTop (nhds (productTangent v d)) :=
  normalized_secants_tendsto _ _ (productCoefficients_hasStrictFDerivAt v) a b d ha hb hne hd

/-- A linear functional on the factors at one site, given by its coefficients. -/
noncomputable def factorFunctional {q : ℕ} (c v : Fin q → ℂ) : ℂ := ∑ s, c s * v s

/-- Contract all sites except one against the specified linear functionals. -/
noncomputable def productSlice {n q : ℕ} (c : LocalFactors n q) (i : Fin n) (s : Fin q) :
    Coefficients n q →ₗ[ℂ] ℂ where
  toFun f := ∑ x, (if x i = s then ∏ j ∈ univ.erase i, c j (x j) else 0) * f x
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem productSlice_productCoefficients {n q : ℕ} (c v : LocalFactors n q) (i : Fin n) (s : Fin q) :
    productSlice c i s (productCoefficients v) =
      (∏ j ∈ univ.erase i, factorFunctional (c j) (v j)) * v i s := by
  classical
  let term (j : Fin n) (t : Fin q) :=
    if j = i then (if t = s then v j t else 0) else c j t * v j t
  change (∑ x : Fin n → Fin q,
    (if x i = s then ∏ j ∈ univ.erase i, c j (x j) else 0) * (∏ j, v j (x j))) = _
  calc
    _ = ∑ x : Fin n → Fin q, ∏ j, term j (x j) := by
      apply sum_congr rfl
      intro x _
      rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (fun j => term j (x j)) (mem_univ i)]
      have he : (∏ j ∈ univ.erase i, term j (x j)) =
          (∏ j ∈ univ.erase i, c j (x j)) * (∏ j ∈ univ.erase i, v j (x j)) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
      rw [he]
      by_cases hx : x i = s <;> simp [term, hx, mul_assoc]
    _ = _ := by
      rw [← Fintype.prod_sum term, ← prod_erase_mul _ _ (mem_univ i)]
      have hl : (∏ j ∈ univ.erase i, ∑ t, term j t) =
          ∏ j ∈ univ.erase i, factorFunctional (c j) (v j) := by
        refine prod_congr rfl fun j hj => ?_
        simp [term, (mem_erase.mp hj).1, factorFunctional]
      rw [hl]
      simp [term]

private theorem tangent_eq_sum_updates {n q : ℕ} (v d : LocalFactors n q) :
    productTangent v d = ∑ j, productCoefficients (Function.update v j (d j)) := by
  classical
  funext x
  rw [productTangent_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  unfold productCoefficients
  rw [← prod_erase_mul _ _ (mem_univ j)]
  have hprod : (∏ k ∈ univ.erase j, Function.update v j (d j) k (x k)) =
      ∏ k ∈ univ.erase j, v k (x k) := by
    exact prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [hprod, Function.update_self]

/-- In a factor chart with normalized base and transverse variations, contracting
the product tangent at site i recovers that site's variation exactly. -/
theorem productSlice_productTangent {n q : ℕ} (c v d : LocalFactors n q)
    (hv : ∀ i, factorFunctional (c i) (v i) = 1)
    (hd : ∀ i, factorFunctional (c i) (d i) = 0) (i : Fin n) (s : Fin q) :
    productSlice c i s (productTangent v d) = d i s := by
  classical
  rw [tangent_eq_sum_updates, map_sum]
  simp_rw [productSlice_productCoefficients]
  rw [sum_eq_single i]
  · rw [Function.update_self]
    have he : (∏ j ∈ univ.erase i, factorFunctional (c j) (Function.update v i (d i) j)) = 1 := by
      apply prod_eq_one
      intro j hj
      rw [Function.update_of_ne (mem_erase.mp hj).1, hv]
    rw [he, one_mul]
  · intro j _ hj
    rw [prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩), zero_mul]
    rw [Function.update_self, hd]
  · simp

/-- If every one-site contraction of a tangent lies in its base ray, its
transverse variation in the factor chart is zero. -/
theorem transverse_variation_eq_zero {n q : ℕ} (c v d : LocalFactors n q)
    (hv : ∀ i, factorFunctional (c i) (v i) = 1)
    (hd : ∀ i, factorFunctional (c i) (d i) = 0)
    (hprop : ∀ i, ∃ α : ℂ, ∀ s, productSlice c i s (productTangent v d) = α * v i s) :
    d = 0 := by
  funext i s
  obtain ⟨α, hα⟩ := hprop i
  have hval (t : Fin q) : d i t = α * v i t :=
    (productSlice_productTangent c v d hv hd i t).symm.trans (hα t)
  have hfunc : factorFunctional (c i) (d i) = α * factorFunctional (c i) (v i) := by
    unfold factorFunctional
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by rw [hval]; ring
  rw [hd, hv, mul_one] at hfunc
  simpa [← hfunc] using hval s

/-- Two product rays in a space with radial slices are orthogonal on
at least two local factors. The coefficient functionals are arbitrary
and give that orthogonality when chosen as inner products. -/
theorem product_rays_two_zero_overlaps {n q : ℕ} (c v w : LocalFactors n q)
    (hv : ∀ i, factorFunctional (c i) (v i) = 1)
    (hw : ∀ i, w i ≠ 0)
    (hslice : ∀ i, ∃ α : ℂ, ∀ s, productSlice c i s (productCoefficients w) = α * v i s)
    (hneq : ¬∃ α : ℂ, productCoefficients w = α • productCoefficients v) :
    ∃ i j : Fin n, i ≠ j ∧ factorFunctional (c i) (w i) = 0 ∧
      factorFunctional (c j) (w j) = 0 := by
  classical
  by_contra! h
  have hlocal (i : Fin n) (hn : ∀ j ∈ univ.erase i, factorFunctional (c j) (w j) ≠ 0) :
      ∃ α : ℂ, ∀ s, w i s = α * v i s := by
    let p := ∏ j ∈ univ.erase i, factorFunctional (c j) (w j)
    have hp : p ≠ 0 := prod_ne_zero_iff.mpr hn
    obtain ⟨α, ha⟩ := hslice i
    refine ⟨α/p, fun s => ?_⟩
    apply mul_left_cancel₀ hp
    rw [← productSlice_productCoefficients c w i s, ha]
    field_simp
  have hnone (i : Fin n) : factorFunctional (c i) (w i) ≠ 0 := by
    intro hi
    have hno (j : Fin n) (hj : j ∈ univ.erase i) : factorFunctional (c j) (w j) ≠ 0 := by
      intro hjz
      have hij := (mem_erase.mp hj).1.symm
      exact h i j hij hi hjz
    obtain ⟨α, ha⟩ := hlocal i hno
    have he : factorFunctional (c i) (w i) = α * factorFunctional (c i) (v i) := by
      unfold factorFunctional
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by rw [ha]; ring
    rw [hi, hv, mul_one] at he
    apply hw i
    funext s
    simp [ha, ← he]
  apply hneq
  choose α hα using fun i => hlocal i (fun j _ => hnone j)
  refine ⟨∏ i, α i, ?_⟩
  funext x
  simp only [productCoefficients, Pi.smul_apply, smul_eq_mul, ← prod_mul_distrib, hα]

end AME113Results
