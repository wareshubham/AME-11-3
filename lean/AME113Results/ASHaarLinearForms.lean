import AME113Results.ASHaarMoments

/-! Haar fourth-moment integration for arbitrary physical linear amplitudes. -/

namespace AME113Results.AS

set_option maxRecDepth 4096

open Finset MeasureTheory
open scoped BigOperators Matrix

noncomputable section

def logicalLinearForm (A : Fin 3 → ℂ) (x : LogicalSpace) : ℂ := ∑ a, A a * x a

def linearFourth (A B C D : Fin 3 → ℂ) (x : LogicalSpace) : ℂ :=
  (logicalLinearForm A x * star (logicalLinearForm B x)) *
    (logicalLinearForm C x * star (logicalLinearForm D x))

theorem linear_pair_expansion (A B : Fin 3 → ℂ) (x : LogicalSpace) :
    logicalLinearForm A x * star (logicalLinearForm B x) =
      ∑ p : LogicalPair, (A p.1 * star (B p.2)) * (x p.1 * star (x p.2)) := by
  unfold logicalLinearForm
  rw [Fintype.sum_prod_type]
  simp only [star_sum, star_mul, sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem linearFourth_expansion (A B C D : Fin 3 → ℂ) :
    linearFourth A B C D = fun x =>
      ∑ p : LogicalPair, ∑ q : LogicalPair,
        ((A p.1 * star (B p.2)) * (C q.1 * star (D q.2))) * fourthMonomial p q x := by
  funext x
  unfold linearFourth
  rw [linear_pair_expansion, linear_pair_expansion, sum_mul_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  unfold fourthMonomial
  ring

theorem linearFourth_integrable {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (A B C D : Fin 3 → ℂ) : Integrable (linearFourth A B C D) μ := by
  rw [linearFourth_expansion]
  apply integrable_finsetSum
  intro p _
  apply integrable_finsetSum
  intro q _
  exact (fourthMonomial_integrable hμ p q).const_mul _

/-- The two pairings in the fourth-moment formula, now integrated for arbitrary
linear amplitudes rather than formal coordinate tensors. -/
theorem integral_linearFourth {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (A B C D : Fin 3 → ℂ) :
    (∫ x, linearFourth A B C D x ∂μ) =
      ((∑ a, A a * star (B a)) * (∑ c, C c * star (D c)) +
        (∑ a, A a * star (D a)) * (∑ c, C c * star (B c))) / 12 := by
  rw [linearFourth_expansion, integral_fourth_combination hμ]
  simp_rw [sphereHaar_fourthMoment hμ]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, h02, h12, h21, h20]
  ring

end
end AME113Results.AS
