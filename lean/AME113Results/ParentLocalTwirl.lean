import AME113Results.ParentWeylTrials

/-! Exact one-site Weyl twirling, derived from the Weyl orthogonality frame. -/

namespace AME113Results.ParentWeylTrials

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {n : ℕ}

theorem localMatrix_conjTranspose (i : Fin n) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (localMatrix i A)ᴴ = localMatrix i Aᴴ := by
  classical
  ext x y
  simp only [localMatrix, Matrix.conjTranspose_apply]
  split_ifs <;> simp_all [eq_comm]

theorem localMatrix_mul_left (i : Fin n) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (B : Matrix (Config n 3) (Config n 3) ℂ) (x y : Config n 3) :
    (localMatrix i A * B) x y =
      ∑ a : Fin 3, A (x i) a * B (Function.update x i a) y := by
  classical
  rw [Matrix.mul_apply]
  trans ∑ z, if ∀ j, j ≠ i → z j = x j then A (x i) (z i) * B z y else 0
  · apply sum_congr rfl
    intro z _
    simp [localMatrix, ite_mul, eq_comm]
  · rw [sum_fixed_off_site]
    simp

theorem localMatrix_mul_right (i : Fin n) (A : Matrix (Fin 3) (Fin 3) ℂ)
    (B : Matrix (Config n 3) (Config n 3) ℂ) (x y : Config n 3) :
    (B * localMatrix i A) x y =
      ∑ b : Fin 3, B x (Function.update y i b) * A b (y i) := by
  classical
  rw [Matrix.mul_apply]
  trans ∑ z, if ∀ j, j ≠ i → z j = y j then B x z * A (z i) (y i) else 0
  · apply sum_congr rfl
    intro z _
    simp [localMatrix, mul_ite]
  · rw [sum_fixed_off_site]
    simp

theorem local_weyl_twirl {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (i : Fin n)
    (A : Matrix (Config n 3) (Config n 3) ℂ) (x y : Config n 3) :
    (∑ u : Trit × Trit,
      ((weylMatrix ζ (singleSiteLabel i u))ᴴ * A *
        weylMatrix ζ (singleSiteLabel i u)) x y) =
      if x i = y i then (3 : ℂ) * ∑ a : Fin 3,
        A (Function.update x i a) (Function.update y i a) else 0 := by
  classical
  simp only [weyl_singleSite, localMatrix_conjTranspose, localMatrix_mul_right,
    localMatrix_mul_left, Matrix.conjTranspose_apply, sum_mul]
  rw [sum_comm]
  conv_lhs => arg 2; ext b; rw [sum_comm]
  have hsum (a b : Fin 3) :
      (∑ u : Trit × Trit, star (localWeyl ζ u a (x i)) *
        A (Function.update x i a) (Function.update y i b) * localWeyl ζ u b (y i)) =
      A (Function.update x i a) (Function.update y i b) *
        ((3 : ℂ) * if a = b ∧ x i = y i then 1 else 0) := by
    rw [← localWeyl_frame hζ a (x i) b (y i), mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  simp_rw [hsum]
  by_cases hxy : x i = y i
  · simp only [hxy, and_true, if_true, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, if_true]
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  · simp [hxy]

end
end AME113Results.ParentWeylTrials
