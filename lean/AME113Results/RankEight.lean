import AME113Results.RankEightData
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AME113Results.RankEight

open scoped BigOperators

/-- The equations for the inverse-pair Pauli weights of a pure three-qutrit state. -/
def SatisfiesDephasing (p : Direction → ℝ) : Prop :=
  ∀ v, ∑ u : Direction, (dephasingEntry v u : ℝ) * p u = 4

/-- All directions having a physical representative of weight at most five have zero weight. -/
def VanishesOnLowWeight (c : Coordinate) (p : Direction → ℝ) : Prop :=
  ∀ u word, IsLowWeightRepresentative c u word → p u = 0

private theorem linear_combination (p : Direction → ℝ)
    (h : SatisfiesDephasing p) (rows : List (Direction × Int)) :
    ∑ u : Direction, (((rows.map fun (v, w) => w * dephasingEntry v u).sum : ℤ) : ℝ) * p u =
      ((rows.map Prod.snd).sum : ℝ) * 4 := by
  induction rows with
  | nil => simp
  | cons term rows ih =>
    obtain ⟨v, w⟩ := term
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul,
      add_mul, Finset.sum_add_distrib]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, h v, ih]

/-- The real dephasing system has no solution for any of the eleven recorded subcodes. -/
theorem no_solution (c : Coordinate) (p : Direction → ℝ) (h : SatisfiesDephasing p)
    (hz : VanishesOnLowWeight c p) : False := by
  let cert := certificate c
  have hcert : ValidCertificate c cert := certificate_valid c
  have heach (u : Direction) : (dualSum cert u : ℝ) * p u = 0 := by
    by_cases hd : dualSum cert u = 0
    · simp [hd]
    · rw [hz u _ (hcert.2 u hd), mul_zero]
  have hzero : ∑ u : Direction, (dualSum cert u : ℝ) * p u = 0 :=
    Finset.sum_eq_zero fun u _ => heach u
  have hlinear : ∑ u : Direction, (dualSum cert u : ℝ) * p u = (rowSum cert : ℝ) * 4 :=
    linear_combination p h cert.rows
  have hneq : (rowSum cert : ℝ) ≠ 0 := by exact_mod_cast hcert.1
  rw [hzero] at hlinear
  exact hneq (by linarith)

end AME113Results.RankEight
