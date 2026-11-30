import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Ame11_3.FourCopyPairOverlaps

/-- The diagonal overlaps bound twice the mixed overlap. For Hermitian
matrices, the coordinates can be real Hilbert--Schmidt coordinates. -/
theorem twice_overlap_le_diagonals {I : Type*} [Fintype I] (x y : I → ℝ) :
    2 * (∑ i, x i * y i) ≤ (∑ i, (x i)^2) + ∑ i, (y i)^2 := by
  have h : ∑ i, 2 * (x i * y i) ≤ ∑ i, ((x i)^2 + (y i)^2) := by
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]
  simpa only [← Finset.mul_sum, Finset.sum_add_distrib] using h

/-- The finite overlap matrix is positive semidefinite. -/
theorem overlap_gram_nonnegative {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, (c i * c j) * ∑ k, x i k * x j k := by
  calc
    0 ≤ ∑ k, (∑ i, c i * x i k)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ k, ∑ i, ∑ j, (c i * x i k) * (c j * x j k) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, (c i * x i k) * (c j * x j k) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, (c i * x i k) * (c j * x j k) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (c i * c j) * ∑ k, x i k * x j k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The Schur complement tests the quadratic form left after a positive pivot. -/
theorem positive_pivot_nonnegative_iff (d u v : ℝ) (hd : 0 < d) :
    (∀ x : ℝ, 0 ≤ d * x^2 + 2 * u * x + v) ↔ 0 ≤ v - u^2 / d := by
  have heq (x : ℝ) : d * x^2 + 2 * u * x + v =
      d * (x + u / d)^2 + (v - u^2 / d) := by
    field_simp [ne_of_gt hd]
    ring
  constructor
  · intro h
    have hh := h (-(u / d))
    rw [heq] at hh
    simpa using hh
  · intro h x
    rw [heq]
    exact add_nonneg (mul_nonneg hd.le (sq_nonneg _)) h

/-- A zero diagonal in a nonnegative quadratic form forces the corresponding
off-diagonal coefficient to vanish. -/
theorem zero_pivot_forces_zero (u v : ℝ)
    (h : ∀ x : ℝ, 0 ≤ 2 * u * x + v) : u = 0 := by
  by_contra hu
  have heq : 2 * u * (-(v + 1) / (2 * u)) + v = -1 := by
    field_simp [hu]
  have hh := h (-(v + 1) / (2 * u))
  rw [heq] at hh
  linarith

end Ame11_3.FourCopyPairOverlaps
