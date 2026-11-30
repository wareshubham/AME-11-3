import AME113Results.ASHaarLinearForms
import AME113Results.ASMixedSwap

/-! Haar average of actual subsystem-swap expectations. -/

namespace AME113Results.AS

open Finset MeasureTheory
open scoped BigOperators Matrix

noncomputable section

theorem sum_four_block_swap {A B C D R : Type*} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [AddCommMonoid R] (f : A → B → C → D → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_comm]

def branchSuperposition {C : Type*} (B : Fin 3 → C → ℂ)
    (y : LogicalSpace) : C → ℂ := fun z => logicalLinearForm (fun a => B a z) y

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

theorem swapExpectation_superposition (S : Finset I)
    (B : Fin 3 → (I → Fin d) → ℂ) :
    (fun y => swapExpectation S (branchSuperposition B y) (branchSuperposition B y)) =
      fun y => ∑ x : I → Fin d, ∑ z : I → Fin d,
        linearFourth (fun a => B a (swapConfig S x z)) (fun a => B a x)
          (fun a => B a (swapConfig S z x)) (fun a => B a z) y := by
  funext y
  unfold swapExpectation
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  unfold linearFourth branchSuperposition
  ring

theorem swapExpectation_superposition_integrable {μ : Measure LogicalSpace}
    [IsProbabilityMeasure μ] (hμ : IsSphereHaar μ) (S : Finset I)
    (B : Fin 3 → (I → Fin d) → ℂ) :
    Integrable (fun y => swapExpectation S (branchSuperposition B y)
      (branchSuperposition B y)) μ := by
  rw [swapExpectation_superposition]
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro z _
  exact linearFourth_integrable hμ _ _ _ _

/-- Haar averaging a pure two-copy input produces the two physical subsystem
pairings. Neither term is a placeholder for a partial-trace identity. -/
theorem integral_swapExpectation_superposition {μ : Measure LogicalSpace}
    [IsProbabilityMeasure μ] (hμ : IsSphereHaar μ) (S : Finset I)
    (B : Fin 3 → (I → Fin d) → ℂ) :
    (∫ y, swapExpectation S (branchSuperposition B y) (branchSuperposition B y) ∂μ) =
      ((∑ a : Fin 3, ∑ b : Fin 3, swapExpectation S (B a) (B b)) +
        (∑ a : Fin 3, ∑ b : Fin 3, swapExpectation Sᶜ (B a) (B b))) / 12 := by
  rw [swapExpectation_superposition, integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun z _ => linearFourth_integrable hμ _ _ _ _),
      integral_linearFourth hμ]
    simp only [← sum_div, sum_add_distrib, sum_mul_sum]
    congr 1
    congr 1
    · rw [sum_four_block_swap]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      unfold swapExpectation
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro z _
      ring
    · rw [sum_four_block_swap]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      unfold swapExpectation
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro x _
      have h₁ : swapConfig Sᶜ z x = swapConfig S x z := by
        funext i
        by_cases hi : i ∈ S <;> simp [swapConfig,hi]
      have h₂ : swapConfig Sᶜ x z = swapConfig S z x := by
        funext i
        by_cases hi : i ∈ S <;> simp [swapConfig,hi]
      rw [h₁,h₂]
      ring
  · intro x _
    exact integrable_finsetSum _ fun z _ => linearFourth_integrable hμ _ _ _ _

end
end AME113Results.AS
