import AME113Results.QutritTopRay

/-!
# Quantitative three-by-three slice estimates

These are bounds on actual complex vector coordinates.  They are the local
geometric step that aligns neighboring lines of the quantum Latin array.
-/

namespace AME113Results.QutritSliceRounding

open Finset
open scoped BigOperators

set_option maxHeartbeats 2000000

theorem three_term_norm_bound (a b c : ℂ) (v : ℝ) (h : ‖a+b+c‖ ≤ v) :
    ‖b‖ ≤ v+‖a‖+‖c‖ := by
  calc
    ‖b‖ = ‖(a+b+c)-a-c‖ := by congr 1; ring
    _ ≤ ‖(a+b+c)-a‖+‖c‖ := norm_sub_le _ _
    _ ≤ (‖a+b+c‖+‖a‖)+‖c‖ := add_le_add (norm_sub_le (a+b+c) a) (le_refl ‖c‖)
    _ ≤ _ := by linarith

theorem norm_product_le_of_unit (a b : ℂ) (t : ℝ)
    (ha : ‖a‖ ≤ t) (hb : ‖b‖ ≤ 1) : ‖a‖*‖b‖ ≤ t := by
  have ht : 0 ≤ t := (norm_nonneg a).trans ha
  simpa only [mul_one] using mul_le_mul ha hb (norm_nonneg b) ht

/-- In the orientation where the first vector has its larger off-diagonal
coordinate in position1, the second row is within squared transverse mass
`121 v²` of the cyclically shifted coordinate rays. -/
theorem oriented_slice_transverse_bounds (A : Fin 3 → Fin 3 → ℂ) (v : ℝ)
    (hv : 0 ≤ v) (hsmall : v ≤ 1/1000)
    (hunit : ∀ j, ∑ i, ‖A i j‖^2 = 1)
    (hdiag : ∀ j, ‖A j j‖ ≤ 2*v)
    (horth : ∀ j k, j ≠ k → ‖∑ i, star (A i j) * A i k‖ ≤ v)
    (horient : ‖A 2 0‖ ≤ ‖A 1 0‖) :
    (‖A 0 0‖^2 + ‖A 2 0‖^2 ≤ 121*v^2) ∧
    (‖A 0 1‖^2 + ‖A 1 1‖^2 ≤ 121*v^2) ∧
    (‖A 1 2‖^2 + ‖A 2 2‖^2 ≤ 121*v^2) := by
  have hone (i j : Fin 3) : ‖A i j‖ ≤ 1 := by
    have hsq : ‖A i j‖^2 ≤ 1 := by
      rw [← hunit j]
      exact single_le_sum (s := (univ : Finset (Fin 3))) (f := fun k => ‖A k j‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith [norm_nonneg (A i j)]
  have hv2 : v^2 ≤ (1/1000 : ℝ)^2 := pow_le_pow_left₀ hv hsmall 2
  have hs0 := hunit 0
  have hs1 := hunit 1
  have hs2 := hunit 2
  simp only [Fin.sum_univ_three] at hs0 hs1 hs2
  have hd0 : ‖A 0 0‖^2 ≤ (2*v)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hdiag 0) 2
  have hd1 : ‖A 1 1‖^2 ≤ (2*v)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hdiag 1) 2
  have hd2 : ‖A 2 2‖^2 ≤ (2*v)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hdiag 2) 2
  have hp : (1/2 : ℝ) ≤ ‖A 1 0‖ := by
    by_contra h
    have hp2 := pow_le_pow_left₀ (norm_nonneg (A 1 0)) (le_of_lt (lt_of_not_ge h)) 2
    have hq2 := pow_le_pow_left₀ (norm_nonneg (A 2 0)) horient 2
    nlinarith
  have h02 := horth 0 2 (by decide)
  simp only [Fin.sum_univ_three] at h02
  have hp12 := three_term_norm_bound (star (A 0 0)*A 0 2)
    (star (A 1 0)*A 1 2) (star (A 2 0)*A 2 2) v h02
  simp only [norm_mul, norm_star] at hp12
  have ha02 := norm_product_le_of_unit (A 0 0) (A 0 2) (2*v) (hdiag 0) (hone 0 2)
  have ha22 : ‖A 2 0‖*‖A 2 2‖ ≤ 2*v := by
    simpa only [mul_comm] using
      norm_product_le_of_unit (A 2 2) (A 2 0) (2*v) (hdiag 2) (hone 2 0)
  have hu12 : ‖A 1 2‖ ≤ 10*v := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (norm_nonneg (A 1 2))]
  have hu12sq : ‖A 1 2‖^2 ≤ (10*v)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu12 2
  have hr : (1/2 : ℝ) ≤ ‖A 0 2‖ := by
    by_contra h
    have hr2 := pow_le_pow_left₀ (norm_nonneg (A 0 2)) (le_of_lt (lt_of_not_ge h)) 2
    nlinarith
  have h12 := horth 1 2 (by decide)
  simp only [Fin.sum_univ_three] at h12
  have h12' : ‖star (A 1 1)*A 1 2 + star (A 0 1)*A 0 2 + star (A 2 1)*A 2 2‖ ≤ v := by
    convert h12 using 1
    congr 1
    ring
  have hp01 := three_term_norm_bound (star (A 1 1)*A 1 2)
    (star (A 0 1)*A 0 2) (star (A 2 1)*A 2 2) v h12'
  simp only [norm_mul, norm_star] at hp01
  have ha11 : ‖A 1 1‖*‖A 1 2‖ ≤ (2*v)*(10*v) :=
    mul_le_mul (hdiag 1) hu12 (norm_nonneg _) (by positivity)
  have ha21 : ‖A 2 1‖*‖A 2 2‖ ≤ 2*v := by
    simpa only [mul_comm] using
      norm_product_le_of_unit (A 2 2) (A 2 1) (2*v) (hdiag 2) (hone 2 1)
  have hu01 : ‖A 0 1‖ ≤ 7*v := by
    have hv40 : 40*v^2 ≤ v := by
      nlinarith [mul_nonneg hv (show 0 ≤ 1-40*v by linarith)]
    nlinarith [mul_nonneg (norm_nonneg (A 0 1)) (sub_nonneg.mpr hr)]
  have hu01sq : ‖A 0 1‖^2 ≤ (7*v)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu01 2
  have ht : (1/2 : ℝ) ≤ ‖A 2 1‖ := by
    by_contra h
    have ht2 := pow_le_pow_left₀ (norm_nonneg (A 2 1)) (le_of_lt (lt_of_not_ge h)) 2
    nlinarith
  have h01 := horth 0 1 (by decide)
  simp only [Fin.sum_univ_three] at h01
  have h01' : ‖star (A 0 0)*A 0 1 + star (A 2 0)*A 2 1 + star (A 1 0)*A 1 1‖ ≤ v := by
    convert h01 using 1
    congr 1
    ring
  have hp20 := three_term_norm_bound (star (A 0 0)*A 0 1)
    (star (A 2 0)*A 2 1) (star (A 1 0)*A 1 1) v h01'
  simp only [norm_mul, norm_star] at hp20
  have ha00 : ‖A 0 0‖*‖A 0 1‖ ≤ (2*v)*(7*v) :=
    mul_le_mul (hdiag 0) hu01 (norm_nonneg _) (by positivity)
  have ha10 : ‖A 1 0‖*‖A 1 1‖ ≤ 2*v := by
    simpa only [mul_comm] using
      norm_product_le_of_unit (A 1 1) (A 1 0) (2*v) (hdiag 1) (hone 1 0)
  have hu20 : ‖A 2 0‖ ≤ 10*v := by
    have hv28 : 28*v^2 ≤ 4*v := by
      nlinarith [mul_nonneg hv (show 0 ≤ 4-28*v by linarith)]
    nlinarith [mul_nonneg (norm_nonneg (A 2 0)) (sub_nonneg.mpr ht)]
  have hu20sq : ‖A 2 0‖^2 ≤ (10*v)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hu20 2
  constructor
  · nlinarith [sq_nonneg v]
  constructor
  · nlinarith [sq_nonneg v]
  · nlinarith [sq_nonneg v]

end AME113Results.QutritSliceRounding
