import AME113Results.ASPartialTrace

/-! Coordinate swap identities for the actual tensor-product Hilbert space. -/

namespace AME113Results.AS

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

/-- Replace precisely the selected coordinates by those of the second input. -/
def swapConfig (S : Finset I) (x y : I → Fin d) : I → Fin d :=
  fun i => if i ∈ S then y i else x i

@[simp] theorem swapConfig_splice (S : Finset I)
    (a b : ConfigOn S d) (z w : ConfigOn Sᶜ d) :
    swapConfig S (splice S a z) (splice S b w) = splice S b z := by
  funext i
  by_cases hi : i ∈ S <;> simp [swapConfig, splice, hi]

omit [Fintype I] in
@[simp] theorem swapConfig_self (S : Finset I) (x : I → Fin d) :
    swapConfig S x x = x := by
  funext i
  simp [swapConfig]

/-- The matrix coefficient of the physical partial swap on two pure copies. -/
def swapExpectation (S : Finset I) (v w : (I → Fin d) → ℂ) : ℂ :=
  ∑ x, ∑ y, star (v x) * star (w y) *
    v (swapConfig S x y) * w (swapConfig S y x)

/-- The swap trick, with both partial traces defined on the physical subsystem. -/
theorem swapExpectation_eq_trace (S : Finset I) (v w : (I → Fin d) → ℂ) :
    swapExpectation S v w = Matrix.trace (reduced S v * reduced S w) := by
  classical
  unfold swapExpectation
  rw [sum_split S]
  simp_rw [sum_split S, swapConfig_splice]
  unfold Matrix.trace
  change _ = ∑ a : ConfigOn S d, ∑ b : ConfigOn S d,
    (∑ z : ConfigOn Sᶜ d, v (splice S a z) * star (v (splice S b z))) *
      (∑ t : ConfigOn Sᶜ d, w (splice S b t) * star (w (splice S a t)))
  simp_rw [sum_mul, mul_sum]
  calc
    _ = ∑ a : ConfigOn S d, ∑ b : ConfigOn S d,
          ∑ z : ConfigOn Sᶜ d, ∑ t : ConfigOn Sᶜ d,
            star (v (splice S a z)) * star (w (splice S b t)) *
              v (splice S b z) * w (splice S a t) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ b : ConfigOn S d, ∑ a : ConfigOn S d,
          ∑ z : ConfigOn Sᶜ d, ∑ t : ConfigOn Sᶜ d,
            star (v (splice S a z)) * star (w (splice S b t)) *
              v (splice S b z) * w (splice S a t) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro t _
      ring

theorem swapExpectation_self (S : Finset I) (v : (I → Fin d) → ℂ) :
    swapExpectation S v v = (purity S v : ℂ) := by
  rw [swapExpectation_eq_trace, purity_eq_trace]

/-- Swapping a subsystem or its complement has the same expectation on equal copies. -/
theorem swapExpectation_compl (S : Finset I) (v : (I → Fin d) → ℂ) :
    swapExpectation Sᶜ v v = swapExpectation S v v := by
  classical
  unfold swapExpectation
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have h₁ : swapConfig Sᶜ x y = swapConfig S y x := by
    funext i
    by_cases hi : i ∈ S <;> simp [swapConfig, hi]
  have h₂ : swapConfig Sᶜ y x = swapConfig S x y := by
    funext i
    by_cases hi : i ∈ S <;> simp [swapConfig, hi]
  rw [h₁,h₂]
  ring

/-- Complementary reductions of a pure state have equal purity. -/
theorem purity_compl (S : Finset I) (v : (I → Fin d) → ℂ) :
    purity Sᶜ v = purity S v := by
  apply Complex.ofReal_injective
  rw [← swapExpectation_self, ← swapExpectation_self, swapExpectation_compl]

/-- A partial trace between possibly distinct pure-state vectors. -/
def crossReduced (S : Finset I) (v w : (I → Fin d) → ℂ) :
    Matrix (ConfigOn S d) (ConfigOn S d) ℂ :=
  fun a b => ∑ z : ConfigOn Sᶜ d, v (splice S a z) * star (w (splice S b z))

/-- The complementary swap is the squared Gram norm of the subsystem slices. -/
theorem swapExpectation_compl_eq_crossReduced (S : Finset I)
    (v w : (I → Fin d) → ℂ) :
    swapExpectation Sᶜ v w =
      ((∑ a, ∑ b, ‖crossReduced S v w a b‖^2 : ℝ) : ℂ) := by
  classical
  have hs (a b : ConfigOn S d) (z t : ConfigOn Sᶜ d) :
      swapConfig Sᶜ (splice S a z) (splice S b t) = splice S a t := by
    funext i
    by_cases hi : i ∈ S <;> simp [swapConfig, splice, hi]
  unfold swapExpectation
  rw [sum_split S]
  simp_rw [sum_split S, hs]
  simp only [Complex.ofReal_sum, ← AME113.mul_star_self_eq, crossReduced,
    star_sum, star_mul, star_star, sum_mul, mul_sum]
  calc
    _ = ∑ a : ConfigOn S d, ∑ b : ConfigOn S d,
          ∑ z : ConfigOn Sᶜ d, ∑ t : ConfigOn Sᶜ d,
            star (v (splice S a z)) * star (w (splice S b t)) *
              v (splice S a t) * w (splice S b z) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro z _
      ring

section MatrixGram

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- The squared Hilbert--Schmidt norm as the trace of a Gram matrix. -/
theorem trace_mul_conjTranspose (M : Matrix A B ℂ) :
    Matrix.trace (M * Mᴴ) = ((∑ a, ∑ b, ‖M a b‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  exact AME113.mul_star_self_eq _

/-- A mixed marginal overlap is the squared Gram norm of the complementary slices. -/
theorem trace_mixed_gram (M : Matrix A B ℂ) (N : Matrix A C ℂ) :
    Matrix.trace ((M*Mᴴ) * (N*Nᴴ)) =
      ((∑ b, ∑ c, ‖(Mᴴ*N) b c‖^2 : ℝ) : ℂ) := by
  rw [← trace_mul_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = Matrix.trace (M * (Mᴴ*N*Nᴴ)) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace ((Mᴴ*N*Nᴴ) * M) := Matrix.trace_mul_comm _ _
    _ = _ := by simp [Matrix.mul_assoc]

end MatrixGram

end
end AME113Results.AS
