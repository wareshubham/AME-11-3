import Ame11_3.WeylZeroPatterns
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

open scoped BigOperators

namespace Ame11_3.TwoQutritWeyl

/-- A nonnegative row of total mass s, capped at m ≥ s/2, has squared
mass at most the value for the pair (m, s - m). -/
theorem rowSquares_le_of_cap {ι : Type*} (row : Finset ι) (p : ι → ℝ) (s m : ℝ)
    (hne : row.Nonempty) (hs : ∑ i ∈ row, p i = s)
    (hm : s / 2 ≤ m) (hp : ∀ i ∈ row, 0 ≤ p i ∧ p i ≤ m) :
    ∑ i ∈ row, (p i)^2 ≤ m^2 + (s - m)^2 := by
  classical
  obtain ⟨a, ha, hmax⟩ := row.exists_max_image p hne
  by_cases hsmall : p a ≤ s / 2
  · have hpoint : ∀ i ∈ row, (p i)^2 ≤ (s / 2) * p i := by
      intro i hi
      have hle := (hmax i hi).trans hsmall
      nlinarith [mul_nonneg (hp i hi).1 (sub_nonneg.mpr hle)]
    have h := Finset.sum_le_sum hpoint
    rw [← Finset.mul_sum, hs] at h
    nlinarith [sq_nonneg (m - s / 2)]
  · have hremaining := Finset.sum_erase_add row p ha
    have hsquares := Finset.sum_erase_add row (fun i => (p i)^2) ha
    have hsum := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := row.erase a) (f := p) (fun i hi => (hp i (Finset.mem_of_mem_erase hi)).1)
    have he : ∑ i ∈ row.erase a, p i = s - p a := by linarith
    rw [he] at hsum
    calc
      ∑ i ∈ row, (p i)^2 = (∑ i ∈ row.erase a, (p i)^2) + (p a)^2 := hsquares.symm
      _ ≤ (s - p a)^2 + (p a)^2 := add_le_add_right hsum _
      _ ≤ m^2 + (s - m)^2 := by
        have hlarge := lt_of_not_ge hsmall
        have hnonneg : 0 ≤ m + p a - s := by linarith
        nlinarith only [mul_nonneg (sub_nonneg.mpr (hp a ha).2) hnonneg]

/-- Joint Weyl caps yield bounds on the total squared expectation of a plane.
The rows are parallel outcome lines of any one of its zero directions. -/
theorem planeWeight_le_of_joint_cap (p : Fin 3 → Fin 3 → ℝ) (m T : ℝ)
    (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ m)
    (hrow : ∀ i, ∑ j, p i j = 1 / 3) (hm : 1 / 6 ≤ m)
    (hparseval : 9 * (∑ i, ∑ j, (p i j)^2) = 1 + 2 * T) :
    T ≤ (27 * (m^2 + (1 / 3 - m)^2) - 1) / 2 := by
  have hrows : ∀ i, (∑ j, (p i j)^2) ≤ m^2 + (1 / 3 - m)^2 := by
    intro i
    exact rowSquares_le_of_cap Finset.univ (p i) (1 / 3) m Finset.univ_nonempty (hrow i)
      (by linarith) (fun j _ => hp i j)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ => hrows i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- The separate one-quarter caps still permit a covering zero set.
Integer coordinates are in units of one eighth. -/
def cappedWitness (r : Ray) : ℤ :=
  if ([4, 10, 11, 12, 15, 20, 23, 24, 25, 28, 29, 34] : List Ray).contains r then 2
  else if ([3, 5, 13, 17, 19, 21, 33, 35] : List Ray).contains r then 1
  else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cappedWitness_valid :
    (∀ r, 0 ≤ cappedWitness r ∧ cappedWitness r ≤ 2) ∧
    (∑ r : Ray, cappedWitness r) = 32 ∧
    (∀ v : Ray, (∑ r : Ray, if pairing (label v) (label r) = 0 then cappedWitness r else 0)
        - 3 * cappedWitness v = 8) ∧
    commutingPlanes.all (fun l => l.any (fun r => cappedWitness r == 0)) = true := by
  decide +kernel

/-- An exact nonnegative row combination with nonnegative left coefficients
and a negative right side rules out every nonnegative real solution. -/
theorem no_solution_of_nonnegative_row_combination {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (b y : ι → ℝ) (x : κ → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (hrows : ∀ i, (∑ j, A i j * x j) ≤ b i)
    (hcoef : ∀ j, 0 ≤ ∑ i, y i * A i j)
    (hrhs : (∑ i, y i * b i) < 0) : False := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    fun i _ => mul_le_mul_of_nonneg_left (hrows i) (hy i)
  have heq : (∑ i, y i * ∑ j, A i j * x j) = ∑ j, (∑ i, y i * A i j) * x j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq] at h
  have hnonneg : 0 ≤ ∑ j, (∑ i, y i * A i j) * x j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hcoef j) (hx j)
  exact (not_lt_of_ge (hnonneg.trans h)) hrhs

end Ame11_3.TwoQutritWeyl
