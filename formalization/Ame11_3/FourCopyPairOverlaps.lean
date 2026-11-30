import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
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

end Ame11_3.FourCopyPairOverlaps
