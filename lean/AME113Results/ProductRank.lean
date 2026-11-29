import AME113Results.AMEFlattening
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.MetricSpace.Sequences

namespace AME113Results

open Finset Filter OpenQuantumProblem35
open scoped BigOperators Topology InnerProductSpace

/-- A product-rank bound allows arbitrary complex factors and coefficients. -/
def HasProductRankAtMost {n : ℕ} (ψ : StateVector n 3) (r : ℕ) : Prop :=
  ∃ (c : Fin r → ℂ) (v : Fin r → LocalFactors n 3),
    ψ = ∑ j, c j • mkStateVector (productCoefficients (v j))

/-- Complex border rank is the closure of the tensors of bounded product rank. -/
def HasComplexBorderRankAtMost {n : ℕ} (ψ : StateVector n 3) (r : ℕ) : Prop :=
  ∃ x : ℕ → StateVector n 3, Tendsto x atTop (nhds ψ) ∧
    ∀ m, HasProductRankAtMost (x m) r

/-- Each factor has squared norm one in the local Hilbert space. -/
def UnitLocalFactors {n : ℕ} (v : LocalFactors n 3) : Prop :=
  ∀ i, ∑ s, ‖v i s‖^2 = 1

private theorem normalize_product {n : ℕ} (v : LocalFactors n 3) :
    ∃ (c : ℂ) (u : LocalFactors n 3), UnitLocalFactors u ∧
      mkStateVector (productCoefficients v) = c • mkStateVector (productCoefficients u) := by
  classical
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    let u : LocalFactors n 3 := fun _ s => if s = 0 then 1 else 0
    refine ⟨0, u, ?_, ?_⟩
    · intro j
      simp [u, apply_ite norm, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · rw [zero_smul]
      apply PiLp.ext
      intro x
      change (∏ j, v j (x j)) = 0
      apply prod_eq_zero (mem_univ i)
      rw [hi, Pi.zero_apply]
  · push Not at hz
    let s (i : Fin n) : ℝ := ‖WithLp.toLp 2 (v i)‖
    have hs (i : Fin n) : 0 < s i := by
      apply norm_pos_iff.mpr
      intro h
      exact hz i (congrArg (fun x : EuclideanSpace ℂ (Fin 3) => x.ofLp) h)
    let u : LocalFactors n 3 := fun i t => ((s i : ℂ)⁻¹) * v i t
    refine ⟨∏ i, (s i : ℂ), u, ?_, ?_⟩
    · intro i
      have hscaled : WithLp.toLp 2 (u i) = (s i : ℂ)⁻¹ • WithLp.toLp 2 (v i) := rfl
      have hu : ‖WithLp.toLp 2 (u i)‖ = 1 := by
        rw [hscaled, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs i).le]
        change (s i)⁻¹ * s i = 1
        exact inv_mul_cancel₀ (hs i).ne'
      have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (u i))
      change ‖WithLp.toLp 2 (u i)‖^2 = ∑ t, ‖u i t‖^2 at h
      rw [hu, one_pow] at h
      exact h.symm
    · apply PiLp.ext
      intro x
      change (∏ i, v i (x i)) = (∏ i, (s i : ℂ)) * ∏ i, u i (x i)
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      change v i (x i) = (s i : ℂ) * ((s i : ℂ)⁻¹ * v i (x i))
      rw [← mul_assoc, mul_inv_cancel₀, one_mul]
      exact_mod_cast (hs i).ne'

theorem HasProductRankAtMost.unit_decomposition {n r : ℕ} {ψ : StateVector n 3}
    (h : HasProductRankAtMost ψ r) :
    ∃ (c : Fin r → ℂ) (v : Fin r → LocalFactors n 3),
      (∀ j, UnitLocalFactors (v j)) ∧ ψ = ∑ j, c j • mkStateVector (productCoefficients (v j)) := by
  obtain ⟨c, v, rfl⟩ := h
  choose s u hun hu using fun j => normalize_product (v j)
  refine ⟨fun j => c j*s j, u, hun, ?_⟩
  exact sum_congr rfl fun j _ => by rw [hu, smul_smul]

/-- The unit factors of finitely many product terms have a common convergent subsequence. -/
theorem unit_product_factors_subseq {n r : ℕ}
    (v : ℕ → Fin r → LocalFactors n 3) (hv : ∀ m j, UnitLocalFactors (v m j)) :
    ∃ u : Fin r → LocalFactors n 3, (∀ j, UnitLocalFactors (u j)) ∧
      ∃ h : ℕ → ℕ, StrictMono h ∧ Tendsto (v ∘ h) atTop (nhds u) := by
  let K := {w : Fin r → LocalFactors n 3 | ∀ j, UnitLocalFactors (w j)}
  have hclosed : IsClosed K := by
    change IsClosed {w : Fin r → LocalFactors n 3 | ∀ j i, ∑ s, ‖w j i s‖^2 = 1}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (by fun_prop) continuous_const
  have hbounded : K ⊆ Metric.closedBall (0 : Fin r → LocalFactors n 3) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro s
    have hl := single_le_sum (f := fun t => ‖w j i t‖^2) (fun _ _ => sq_nonneg _) (mem_univ s)
    have ht : ∑ t, ‖w j i t‖^2 = 1 := hw j i
    rw [ht] at hl
    nlinarith
  exact ((isCompact_closedBall _ _).of_isClosed_subset hclosed hbounded).tendsto_subseq hv

theorem productCoefficients_continuous {n q : ℕ} :
    Continuous (productCoefficients : LocalFactors n q → Coefficients n q) := by
  unfold productCoefficients
  fun_prop

/-- The left factors in the coordinate convention of `splitEquiv`. -/
def cutLeft (v : LocalFactors 11 3) (π : Equiv.Perm (Fin 11)) : LocalFactors 5 3 :=
  fun i => v (π.symm (leftIndex (by decide : 5 ≤ 11) i))

/-- The right factors in the coordinate convention of `splitEquiv`. -/
def cutRight (v : LocalFactors 11 3) (π : Equiv.Perm (Fin 11)) : LocalFactors 6 3 :=
  fun j => v (π.symm (rightIndex (by decide : 5 ≤ 11) j))

theorem productCoefficients_split (v : LocalFactors 11 3) (π : Equiv.Perm (Fin 11))
    (a : Config 5 3) (z : Config 6 3) :
    productCoefficients v (AME113.splitEquiv π (a,z)) =
      productCoefficients (cutLeft v π) a * productCoefficients (cutRight v π) z := by
  unfold productCoefficients
  rw [← π.symm.prod_comp (fun i => v i ((AME113.splitEquiv π) (a,z) i)),
    Fin.prod_univ_add (a := 5) (b := 6)]
  congr 1
  · apply prod_congr rfl
    intro i _
    have hi : Fin.castAdd 6 i = leftIndex (by norm_num : 5 ≤ 11) i := rfl
    simp [cutLeft, AME113.splitEquiv_apply, permuteConfig, hi]
  · apply prod_congr rfl
    intro j _
    have hj : Fin.natAdd 5 j = rightIndex (by norm_num : 5 ≤ 11) j := by
      apply Fin.ext
      simp [rightIndex, Nat.add_comm]
    simp [cutRight, AME113.splitEquiv_apply, permuteConfig, hj]

theorem cutRight_continuous (π : Equiv.Perm (Fin 11)) : Continuous (fun v => cutRight v π) := by
  unfold cutRight
  fun_prop

/-- The flattening image of a product decomposition is contained in the
span of the right factors of the terms. -/
theorem ameFlattening_range_le_product_span {r : ℕ}
    (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (c : Fin r → ℂ) (v : Fin r → LocalFactors 11 3)
    (hψ : ψ = ∑ j, c j • mkStateVector (productCoefficients (v j))) :
    ameFlatteningRange ψ π ≤
      Submodule.span ℂ (Set.range fun j => mkStateVector (productCoefficients (cutRight (v j) π))) := by
  rintro _ ⟨u, rfl⟩
  let w (j : Fin r) := mkStateVector (productCoefficients (cutRight (v j) π))
  have he (x : Config 11 3) : ψ x = ∑ j, c j * productCoefficients (v j) x := by
    rw [hψ]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  let coefficient (j : Fin r) :=
    ∑ a : Config 5 3, (Real.sqrt 243 : ℂ) * (c j * productCoefficients (cutLeft (v j) π) a) * u a
  have hf : ameFlattening ψ π u = ∑ j, coefficient j • w j := by
    apply PiLp.ext
    intro z
    rw [ameFlattening_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change (∑ a : Config 5 3, (Real.sqrt 243 : ℂ) * ψ (AME113.splitEquiv π (a,z)) * u a) = _
    rw [show (∑ a : Config 5 3, (Real.sqrt 243 : ℂ) * ψ (AME113.splitEquiv π (a,z)) * u a) =
      ∑ a, ∑ j, ((Real.sqrt 243 : ℂ) * (c j * productCoefficients (cutLeft (v j) π) a) * u a) *
        productCoefficients (cutRight (v j) π) z from by
          apply sum_congr rfl
          intro a _
          rw [he]
          simp_rw [productCoefficients_split, mul_sum, sum_mul]
          exact sum_congr rfl fun _ _ => by ring, sum_comm]
    apply sum_congr rfl
    intro j _
    change _ = coefficient j * productCoefficients (cutRight (v j) π) z
    dsimp only [coefficient]
    rw [sum_mul]
  change ameFlattening ψ π u ∈ Submodule.span ℂ (Set.range w)
  rw [hf]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- At the flattening rank, the right factors form a basis for its image. -/
theorem product_factors_span_of_injective_flattening
    (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (c : Fin 243 → ℂ) (v : Fin 243 → LocalFactors 11 3)
    (hψ : ψ = ∑ j, c j • mkStateVector (productCoefficients (v j)))
    (hinj : Function.Injective (ameFlattening ψ π)) :
    let w (j : Fin 243) := mkStateVector (productCoefficients (cutRight (v j) π))
    (∀ j, w j ∈ ameFlatteningRange ψ π) ∧ LinearIndependent ℂ w := by
  classical
  dsimp
  let w (j : Fin 243) := mkStateVector (productCoefficients (cutRight (v j) π))
  let W := Submodule.span ℂ (Set.range w)
  have hdim : Module.finrank ℂ (ameFlatteningRange ψ π) = 243 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    norm_num [Fintype.card_fun]
  have hsize : Module.finrank ℂ W ≤ 243 := by
    have h : Module.finrank ℂ W ≤ Fintype.card (Fin 243) := finrank_range_le_card (R := ℂ) w
    simpa only [Fintype.card_fin] using h
  have hle : ameFlatteningRange ψ π ≤ W := ameFlattening_range_le_product_span ψ π c v hψ
  have hEq : ameFlatteningRange ψ π = W :=
    Submodule.eq_of_le_of_finrank_le hle (hdim ▸ hsize)
  refine ⟨fun j => ?_, ?_⟩
  · rw [hEq]
    exact Submodule.subset_span (Set.mem_range_self j)
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 243) = Module.finrank ℂ W
    rw [← hEq, hdim, Fintype.card_fin]

end AME113Results
