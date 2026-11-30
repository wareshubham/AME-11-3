import AME113Results.ASMixedSwap
import Mathlib.Algebra.Star.StarProjection
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A trace bound for a projection compressed to a finite family of vectors. -/

namespace AME113Results.AS

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

variable {A I : Type*} [Fintype A] [Fintype I]

def quadratic (P : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (star v ⬝ᵥ (P *ᵥ v)).re

theorem projection_quadratic_eq (P : Matrix I I ℂ) (hP : IsStarProjection P)
    (v : I → ℂ) : quadratic P v = ∑ i, ‖(P *ᵥ v) i‖^2 := by
  have hs : Pᴴ=P := hP.isSelfAdjoint
  have hi : P*P=P := hP.isIdempotentElem
  have he : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ v) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hs, hi, ← Matrix.dotProduct_mulVec]
  have hr := congrArg Complex.re he
  unfold quadratic
  rw [← hr]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_comm, AME113.mul_star_self_eq]
  rfl

theorem norm_combination_sq_le (x : A → ℂ) (F : A → I → ℂ) :
    (∑ i, ‖∑ a, x a * F a i‖^2) ≤
      (∑ a, ‖x a‖^2) * ∑ a, ∑ i, ‖F a i‖^2 := by
  classical
  have hpoint (i : I) : ‖∑ a, x a * F a i‖^2 ≤
      (∑ a, ‖x a‖^2) * (∑ a, ‖F a i‖^2) := by
    have ht : ‖∑ a, x a * F a i‖ ≤ ∑ a, ‖x a‖ * ‖F a i‖ := by
      simpa only [norm_mul] using norm_sum_le univ (fun a => x a * F a i)
    have hn : 0 ≤ ∑ a, ‖x a‖ * ‖F a i‖ :=
      sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hc := sum_mul_sq_le_sq_mul_sq univ (fun a => ‖x a‖) (fun a => ‖F a i‖)
    have hv := norm_nonneg (∑ a, x a * F a i)
    nlinarith
  calc
    _ ≤ ∑ i, (∑ a, ‖x a‖^2) * (∑ a, ‖F a i‖^2) := sum_le_sum fun i _ => hpoint i
    _ = _ := by rw [← mul_sum, sum_comm]

/-- Cauchy--Schwarz controls any vector in the compressed span by its row trace. -/
theorem projection_combination_le (P : Matrix I I ℂ) (hP : IsStarProjection P)
    (x : A → ℂ) (F : A → I → ℂ) :
    quadratic P (fun i => ∑ a, x a * F a i) ≤
      (∑ a, ‖x a‖^2) * ∑ a, quadratic P (F a) := by
  classical
  simp_rw [projection_quadratic_eq P hP]
  have he (i : I) :
      (P *ᵥ (fun i => ∑ a, x a * F a i)) i = ∑ a, x a * (P *ᵥ F a) i := by
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  exact norm_combination_sq_le x (fun a => P *ᵥ F a)

end
end AME113Results.AS
