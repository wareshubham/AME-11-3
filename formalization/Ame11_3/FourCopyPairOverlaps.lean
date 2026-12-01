import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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

/-- The Gram quadratic form is the squared norm of the linear combination. -/
theorem overlap_gram_eq_sum_sq {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (c : I → ℝ) :
    (∑ i, ∑ j, (c i * c j) * ∑ k, x i k * x j k) =
        ∑ k, (∑ i, c i * x i k)^2 := by
  symm
  calc
    (∑ k, (∑ i, c i * x i k)^2) = ∑ k, ∑ i, ∑ j, (c i * x i k) * (c j * x j k) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, (c i * x i k) * (c j * x j k) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, (c i * x i k) * (c j * x j k) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (c i * c j) * ∑ k, x i k * x j k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The finite overlap matrix is positive semidefinite. -/
theorem overlap_gram_nonnegative {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, (c i * c j) * ∑ k, x i k * x j k := by
  rw [overlap_gram_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A common inner product of one with a vector of squared norm d gives a
rank-one lower bound for the Gram matrix. For density matrices the common
vector is the identity operator in real Hilbert--Schmidt coordinates. -/
theorem trace_one_gram_lower {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (u : J → ℝ) (c : I → ℝ) (d : ℝ)
    (hd : 0 < d) (hnorm : ∑ k, (u k)^2 = d)
    (htrace : ∀ i, ∑ k, x i k * u k = 1) :
    (∑ i, c i)^2 / d ≤ ∑ i, ∑ j, (c i * c j) * ∑ k, x i k * x j k := by
  let y (k : J) : ℝ := ∑ i, c i * x i k
  have hdot : (∑ k, y k * u k) = ∑ i, c i := by
    simp only [y, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, htrace, mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y u
  rw [hdot, hnorm] at hcs
  rw [overlap_gram_eq_sum_sq]
  exact (div_le_iff₀ hd).2 hcs

/-- A quadratic test of a weighted matrix is linear in the weights. -/
theorem quadratic_cut_linear {I J : Type*} [Fintype I] [Fintype J]
    (a : J → I → I → ℝ) (w : J → ℝ) (v : I → ℝ) :
    (∑ i, ∑ j, (v i * v j) * ∑ k, w k * a k i j) =
        ∑ k, w k * (∑ i, ∑ j, (v i * v j) * a k i j) := by
  simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ k, (v i * v j) * (w k * a k i j)) =
        ∑ i, ∑ k, ∑ j, (v i * v j) * (w k * a k i j) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (v i * v j) * (w k * a k i j) := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, w k * (v i * v j * a k i j) := by
      exact Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Adding a kernel vector does not change a symmetric quadratic form.
This is the step used to eliminate coordinates covered by a kernel basis. -/
theorem quadratic_add_kernel {I : Type*} [Fintype I]
    (a : I → I → ℝ) (x k : I → ℝ) (hsym : ∀ i j, a i j = a j i)
    (hk : ∀ i, ∑ j, a i j * k j = 0) :
    (∑ i, (x i + k i) * ∑ j, a i j * (x j + k j)) =
      ∑ i, x i * ∑ j, a i j * x j := by
  have hinner (i : I) :
      (∑ j, a i j * (x j + k j)) = ∑ j, a i j * x j := by
    simp_rw [mul_add, Finset.sum_add_distrib, hk, add_zero]
  have hcross : (∑ i, k i * ∑ j, a i j * x j) = 0 := by
    calc
      (∑ i, k i * ∑ j, a i j * x j) = ∑ i, ∑ j, k i * (a i j * x j) := by
        simp only [Finset.mul_sum]
      _ = ∑ j, ∑ i, k i * (a i j * x j) := Finset.sum_comm
      _ = ∑ j, x j * ∑ i, a j i * k i := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
      _ = 0 := by simp [hk]
  simp_rw [hinner, add_mul, Finset.sum_add_distrib]
  rw [hcross, add_zero]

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

/-- Equal squared norms and overlap force two vectors to agree. This
identifies the two compressed sign outcomes in the four-standard profile. -/
theorem equal_vectors_of_overlap {I : Type*} [Fintype I] (x y : I → ℝ) (c : ℝ)
    (hx : ∑ i, (x i)^2 = c) (hy : ∑ i, (y i)^2 = c)
    (hxy : ∑ i, x i * y i = c) : x = y := by
  have hzero : (∑ i, (x i - y i)^2) = 0 := by
    calc
      (∑ i, (x i - y i)^2) = (∑ i, (x i)^2) + (∑ i, (y i)^2) -
          2 * (∑ i, x i * y i) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hx, hy, hxy]; ring
  have hpoint := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - y i))).mp hzero
  funext i
  have hi := hpoint i (Finset.mem_univ i)
  nlinarith [sq_nonneg (x i - y i)]

/-- Diagonal and cross entries of the averaged fourfold rotation agree.
The sine coordinate of the 120-degree rotation has square 3/4. -/
theorem four_standard_projection_coefficients (s : ℝ) (hs : s^2 = 3/4) :
    (1 + 2 * (-(1/2) : ℝ)^4) / 3 = (2 * s^4) / 3 ∧
    (2 * s^4) / 3 = (3/8 : ℝ) := by
  have h4 : s^4 = (3/4 : ℝ)^2 := by
    calc s^4 = (s^2)^2 := by ring
      _ = _ := by rw [hs]
  rw [h4]
  norm_num

/-- A zero Gram quadratic form certifies a linear relation among the vectors. -/
theorem gram_zero_implies_linear_relation {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (c : I → ℝ)
    (h : (∑ i, ∑ j, (c i * c j) * ∑ k, x i k * x j k) = 0) :
    ∀ k, ∑ i, c i * x i k = 0 := by
  rw [overlap_gram_eq_sum_sq] at h
  intro k
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (∑ i, c i * x i j))).mp h k (Finset.mem_univ k)
  nlinarith

/-- A trace and squared trace bound individual eigenvalues. The hypothesis
on the other eigenvalues is the scalar Cauchy--Schwarz inequality. -/
theorem spectral_variance_cap (r x s v u : ℝ) (hr : 0 < r) (hu : 0 ≤ u)
    (hrest : s^2 ≤ (r - 1) * v)
    (hupper : (r - 1) * (r * (x^2 + v) - (x + s)^2) ≤ u^2) :
    x ≤ (x + s + u) / r := by
  have hvariance : (r * x - (x + s))^2 ≤ (r - 1) * (r * (x^2 + v) - (x + s)^2) := by
    apply sub_nonneg.mp
    calc
      0 ≤ r * ((r - 1) * v - s^2) := mul_nonneg hr.le (sub_nonneg.mpr hrest)
      _ = _ := by ring
  have hsquare := hvariance.trans hupper
  apply (le_div_iff₀ hr).2
  by_contra! ht
  have hprod := mul_pos (show 0 < r*x - (x+s) - u by linarith)
    (show 0 < r*x - (x+s) + u by linarith)
  nlinarith

end Ame11_3.FourCopyPairOverlaps
