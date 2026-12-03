import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
Finite spectral core of the zero-cubic endpoint and rank-preserving rounding.
The spectrum, trace moments, and interval cap are explicit hypotheses.
This file does not yet construct the spectrum from a physical AME state
or formalize the decoder and partial-transpose identities.
-/

namespace AME113Results.CubicEndpointSpectrum

open Finset
open scoped BigOperators

noncomputable section

def defect (x : ℝ) : ℝ := (1 + x) * (x - 1/2)^2
def rounded (x : ℝ) : ℝ := if x ≤ -1/4 then 1 else 0
def affine (x : ℝ) : ℝ := (1 - 2*x)/3
def indicatorApprox (x : ℝ) : ℝ := (4/9)*(x-1/2)^2

theorem defect_nonneg {x : ℝ} (hx : -1 ≤ x) : 0 ≤ defect x := by
  unfold defect
  exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Pointwise squared error of the actual nearest-endpoint rounding. -/
theorem rounding_sq_le (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    (rounded x - affine x)^2 ≤ (16/27)*defect x := by
  unfold rounded affine defect
  split_ifs with h
  · have hfactor : (3/4 : ℝ)*(x+1) ≤ (x-1/2)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ -x-1/4 by linarith)
        (show 0 ≤ 2-x by linarith)]
    have hp := mul_nonneg (show 0 ≤ x+1 by linarith)
      (sub_nonneg.mpr hfactor)
    nlinarith
  · have hp := mul_nonneg (show 0 ≤ x+1/4 by linarith) (sq_nonneg (x-1/2))
    nlinarith

/-- The indicator error is controlled by the same nonnegative cubic. -/
theorem indicator_error_le (x : ℝ) (hl : -1 ≤ x) (hu : x ≤ 1) :
    |rounded x - indicatorApprox x| ≤ (16/9)*defect x := by
  unfold rounded indicatorApprox defect
  split_ifs with h
  · have hnon : 0 ≤ 1-(4/9 : ℝ)*(x-1/2)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith)
        (show 0 ≤ 2-x by linarith)]
    rw [abs_of_nonneg hnon]
    have hfactor : 0 ≤ 4*(x-1/2)^2-(2-x) := by
      nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith)
        (show 0 ≤ -4*x-1 by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith) hfactor]
  · have hnon : 0-(4/9 : ℝ)*(x-1/2)^2 ≤ 0 := by
      nlinarith [sq_nonneg (x-1/2)]
    rw [abs_of_nonpos hnon]
    nlinarith [mul_nonneg (show 0 ≤ x+1/4 by linarith) (sq_nonneg (x-1/2)),
      sq_nonneg (x-1/2)]

abbrev Spectrum := Fin 729 → ℝ

def cubic (z : Spectrum) : ℝ := (∑ i, z i ^ 3)/729

def roundedRank (z : Spectrum) : ℕ := ∑ i, if z i ≤ -1/4 then 1 else 0

theorem defect_sum_eq (z : Spectrum) (h1 : ∑ i, z i = 243) :
    ∑ i, defect (z i) = 729*cubic z := by
  calc
    _ = ∑ i, (z i^3 - (3/4 : ℝ)*z i + 1/4) := by
      apply sum_congr rfl
      intro i _
      unfold defect
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h1]
      unfold cubic
      ring

theorem indicator_sum_eq (z : Spectrum) (h1 : ∑ i, z i = 243)
    (h2 : ∑ i, z i^2 = 243) :
    ∑ i, indicatorApprox (z i) = 81 := by
  calc
    _ = ∑ i, ((4/9 : ℝ)*z i^2 - (4/9)*z i + 1/9) := by
      apply sum_congr rfl
      intro i _
      unfold indicatorApprox
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h1,h2]
      norm_num

theorem cubic_nonneg (z : Spectrum) (hl : ∀ i, -1 ≤ z i)
    (h1 : ∑ i, z i = 243) : 0 ≤ cubic z := by
  have h : 0 ≤ ∑ i, defect (z i) := sum_nonneg fun i _ => defect_nonneg (hl i)
  rw [defect_sum_eq z h1] at h
  linarith

/-- All 729 eigenvalues lie in the two-point set at the exact endpoint. -/
theorem endpoint_spectrum (z : Spectrum) (hl : ∀ i, -1 ≤ z i)
    (h1 : ∑ i, z i = 243) (hz : cubic z = 0) :
    ∀ i, z i = -1 ∨ z i = 1/2 := by
  intro i
  have h := single_le_sum (s := (univ : Finset (Fin 729)))
    (f := fun j => defect (z j)) (fun j _ => defect_nonneg (hl j)) (mem_univ i)
  rw [defect_sum_eq z h1,hz,mul_zero] at h
  have he : defect (z i) = 0 := le_antisymm h (defect_nonneg (hl i))
  unfold defect at he
  rcases mul_eq_zero.mp he with hzero | hzero
  · left
    linarith
  · right
    rw [pow_two] at hzero
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hzero)

/-- Squared Frobenius error bound for the rounded eigenvalues of R. -/
theorem spectral_rounding_bound (z : Spectrum) (hl : ∀ i, -1 ≤ z i)
    (hu : ∀ i, z i ≤ 1) (h1 : ∑ i, z i = 243) :
    ∑ i, (rounded (z i) - affine (z i))^2 ≤ 432*cubic z := by
  have h := sum_le_sum (s := (univ : Finset (Fin 729))) fun i _ =>
    rounding_sq_le (z i) (hl i) (hu i)
  rw [← mul_sum, defect_sum_eq z h1] at h
  linarith

theorem rounded_sum_eq (z : Spectrum) :
    ∑ i, rounded (z i) = (roundedRank z : ℝ) := by
  unfold roundedRank
  push_cast
  rfl

/-- The integer rank deviation is bounded by 1296 times the cubic moment. -/
theorem rounded_rank_deviation (z : Spectrum) (hl : ∀ i, -1 ≤ z i)
    (hu : ∀ i, z i ≤ 1) (h1 : ∑ i, z i = 243) (h2 : ∑ i, z i^2 = 243) :
    |(roundedRank z : ℝ)-81| ≤ 1296*cubic z := by
  have hpos : ∀ i, rounded (z i) - indicatorApprox (z i) ≤ (16/9)*defect (z i) :=
    fun i => (le_abs_self _).trans (indicator_error_le (z i) (hl i) (hu i))
  have hneg : ∀ i, indicatorApprox (z i) - rounded (z i) ≤ (16/9)*defect (z i) := by
    intro i
    have h := (abs_le.mp (indicator_error_le (z i) (hl i) (hu i))).1
    linarith
  have hp := sum_le_sum (s := (univ : Finset (Fin 729))) fun i _ => hpos i
  have hn := sum_le_sum (s := (univ : Finset (Fin 729))) fun i _ => hneg i
  rw [sum_sub_distrib, rounded_sum_eq, indicator_sum_eq z h1 h2,
    ← mul_sum, defect_sum_eq z h1] at hp
  rw [sum_sub_distrib, rounded_sum_eq, indicator_sum_eq z h1 h2,
    ← mul_sum, defect_sum_eq z h1] at hn
  apply abs_le.mpr
  constructor <;> linarith

/-- Strict small-cubic threshold forces the rank to be exactly 81. -/
theorem rounded_rank_eq (z : Spectrum) (hl : ∀ i, -1 ≤ z i)
    (hu : ∀ i, z i ≤ 1) (h1 : ∑ i, z i = 243) (h2 : ∑ i, z i^2 = 243)
    (he : cubic z < 1/1296) : roundedRank z = 81 := by
  have h := abs_le.mp (rounded_rank_deviation z hl hu h1 h2)
  have hlo : (80 : ℝ) < roundedRank z := by linarith [h.1]
  have hhi : (roundedRank z : ℝ) < 82 := by linarith [h.2]
  have hlN : 80 < roundedRank z := by exact_mod_cast hlo
  have hhN : roundedRank z < 82 := by exact_mod_cast hhi
  omega

end
end AME113Results.CubicEndpointSpectrum
