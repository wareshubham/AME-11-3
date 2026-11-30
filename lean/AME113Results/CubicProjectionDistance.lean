import AME113Results.SymmetricWeyl
import AME113Results.CommutingProjectionBounds
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Exact distance to the actual fixed-space projector of an order-three
unitary, together with the finite product projection estimate. -/

namespace AME113Results.CubicProjectionDistance

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Config n 3) (Config n 3) ℂ

theorem average_isStarProjection (U : Mat n) (h3 : U^3 = 1) (hu : Uᴴ*U = 1) :
    IsStarProjection (cyclicAverage U) :=
  ⟨cyclicAverage_idempotent U h3,cyclicAverage_selfAdjoint U h3 hu⟩

theorem average_clm_isStarProjection (U : Mat n) (h3 : U^3 = 1) (hu : Uᴴ*U = 1) :
    IsStarProjection ((Matrix.toEuclideanCLM (n := Config n 3) (𝕜 := ℂ)) (cyclicAverage U)) :=
  (average_isStarProjection U h3 hu).map (Matrix.toEuclideanCLM (n := Config n 3) (𝕜 := ℂ))

theorem average_expectation_re (U : Mat n) (h3 : U^3 = 1) (hu : Uᴴ*U = 1)
    (ψ : StateVector n 3) :
    (expectation ψ (cyclicAverage U)).re = (‖ψ‖^2+2*(expectation ψ U).re)/3 := by
  have hstar : Uᴴ = U^2 := by
    calc
      Uᴴ = Uᴴ*(U*U^2) := by rw [← pow_succ',h3,mul_one]
      _ = U^2 := by rw [← Matrix.mul_assoc,hu,one_mul]
  have hI : expectation ψ 1 = (‖ψ‖^2 : ℂ) := by
    rw [expectation_inner,matrixAct_one,inner_self_eq_norm_sq_to_K]
    rfl
  have ha := expectation_adjoint ψ U
  rw [hstar] at ha
  rw [cyclicAverage,expectation_smul,expectation_add,expectation_add,hI,ha]
  norm_num [Complex.mul_re,Complex.add_re,← Complex.ofReal_pow]
  ring

theorem average_expectation_norm (U : Mat n) (h3 : U^3 = 1) (hu : Uᴴ*U = 1)
    (ψ : StateVector n 3) :
    expectation ψ (cyclicAverage U) = (‖matrixAct (cyclicAverage U) ψ‖^2 : ℂ) := by
  simpa only [ternaryProjector,neg_zero,ternaryCharacter_zero,one_smul] using
    expectation_ternaryProjector (ζ := 1) (by norm_num) U h3 hu ψ 0

theorem average_distance (U : Mat n) (h3 : U^3 = 1) (hu : Uᴴ*U = 1)
    (ψ : StateVector n 3) :
    ‖ψ-matrixAct (cyclicAverage U) ψ‖^2 = ‖matrixAct U ψ-ψ‖^2/3 := by
  have hs := CommutingProjectionBounds.projection_norm_split
    (average_clm_isStarProjection U h3 hu) ψ
  change ‖ψ‖^2 = ‖matrixAct (cyclicAverage U) ψ‖^2 +
    ‖ψ-matrixAct (cyclicAverage U) ψ‖^2 at hs
  have hp := congrArg Complex.re (average_expectation_norm U h3 hu ψ)
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hp
  rw [average_expectation_re U h3 hu ψ] at hp
  have he : ‖matrixAct U ψ-ψ‖^2 = 2*‖ψ‖^2-2*(expectation ψ U).re := by
    rw [norm_sub_sq (𝕜 := ℂ),matrixAct_norm_of_unitary U hu,inner_re_symm]
    rw [← expectation_inner]
    change ‖ψ‖^2-2*(expectation ψ U).re+‖ψ‖^2 = _
    ring
  linarith

theorem average_commute {U V : Mat n} (h : Commute U V) :
    Commute U (cyclicAverage V) := by
  change U * cyclicAverage V = cyclicAverage V * U
  rw [cyclicAverage,Matrix.mul_smul,Matrix.smul_mul,mul_add,mul_add,
    add_mul,add_mul,mul_one,one_mul,h.eq,(h.pow_right 2).eq]

/-- Any operator fixing one factor and commuting with all factors fixes the
whole product. -/
theorem fixed_list_prod (U : Mat n) (l : List (Mat n))
    (hc : ∀ P ∈ l, Commute U P) (hf : ∃ P ∈ l, U*P=P) : U*l.prod=l.prod := by
  induction l with
  | nil => simp at hf
  | cons P l ih =>
    obtain ⟨Q,hQ,hfix⟩ := hf
    rcases List.mem_cons.mp hQ with hQ | hQ
    · subst Q
      rw [List.prod_cons,← Matrix.mul_assoc,hfix]
    · have ht := ih (fun R hR => hc R (List.mem_cons_of_mem _ hR)) ⟨Q,hQ,hfix⟩
      rw [List.prod_cons,← Matrix.mul_assoc,(hc P List.mem_cons_self).eq,
        Matrix.mul_assoc,ht]

theorem list_sum_bound {α : Type*} (l : List α) (f : α → ℝ) (a : ℝ)
    (h : ∀ x ∈ l, f x ≤ a) : (l.map f).sum ≤ l.length*a := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem projection_distance_le (S : Submodule ℂ (StateVector n 3))
    (ψ v : StateVector n 3) (hv : v ∈ S) :
    ‖ψ-S.starProjection ψ‖^2 ≤ ‖ψ-v‖^2 := by
  have ho := S.starProjection_inner_eq_zero ψ (S.starProjection ψ-v)
    (S.sub_mem (S.starProjection_apply_mem ψ) hv)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (ψ-S.starProjection ψ) (S.starProjection ψ-v) ho
  rw [show (ψ-S.starProjection ψ)+(S.starProjection ψ-v)=ψ-v by abel] at he
  nlinarith [sq_nonneg ‖S.starProjection ψ-v‖]

end
end AME113Results.CubicProjectionDistance
