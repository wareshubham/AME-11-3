import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Quantitative principal angles of nearby unit complex numbers

The derivative of arcsine is bounded by `21/20` on `[-1/4,1/4]`.
This rational constant is slightly larger than the optimal local derivative
bound and suffices for the qutrit determinant-one phase correction.
-/

namespace AME113Results.QutritPrincipalAngle

open Finset
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 400000

theorem arcsin_derivative_bound {x : ℝ} (hx : |x| ≤ 1/4) :
    ‖1 / Real.sqrt (1-x^2)‖ ≤ (21/20 : ℝ) := by
  have hx2 : x^2 ≤ (1/4 : ℝ)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 1/4)).mpr hx
  have hs : (20/21 : ℝ) ≤ Real.sqrt (1-x^2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hspos : 0 < Real.sqrt (1-x^2) := lt_of_lt_of_le (by norm_num) hs
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hspos)]
  apply (div_le_iff₀ hspos).mpr
  nlinarith

theorem abs_arcsin_le {x : ℝ} (hx : |x| ≤ 1/4) :
    |Real.arcsin x| ≤ (21/20 : ℝ)*|x| := by
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arcsin) (f' := fun t => 1 / Real.sqrt (1-t^2))
    (s := Set.Icc (-(1/4 : ℝ)) (1/4)) (x := 0) (y := x)
    (C := (21/20 : ℝ))
    (fun t ht => (Real.hasDerivAt_arcsin (by linarith [ht.1])
      (by linarith [ht.2])).hasDerivWithinAt)
    (fun t ht => arcsin_derivative_bound (abs_le.mpr ht))
    (convex_Icc _ _) (by constructor <;> norm_num) (abs_le.mp hx)
  simpa only [Real.arcsin_zero, sub_zero, Real.norm_eq_abs] using hm

theorem exp_arg_of_norm_one {r : ℂ} (hr : ‖r‖ = 1) :
    Complex.exp (Complex.I * (Complex.arg r : ℂ)) = r := by
  have h := Complex.norm_mul_exp_arg_mul_I r
  simpa only [hr, Complex.ofReal_one, one_mul, mul_comm, mul_one] using h

theorem principal_angle_bound {r : ℂ} (hr : ‖r‖ = 1)
    (hnear : ‖r-1‖ ≤ (1/2 : ℝ)) :
    |Complex.arg r| ≤ (21/20 : ℝ)*‖r-1‖ := by
  have hsin : ‖r-1‖ = 2*|Real.sin (Complex.arg r/2)| := by
    simpa only [exp_arg_of_norm_one hr, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg r)
  have hs : |Real.sin (Complex.arg r/2)| ≤ (1/4 : ℝ) := by
    linarith
  have ha := abs_arcsin_le hs
  have hlo : -(Real.pi/2) ≤ Complex.arg r/2 := by
    linarith [Complex.neg_pi_lt_arg r]
  have hhi : Complex.arg r/2 ≤ Real.pi/2 := by
    linarith [Complex.arg_le_pi r]
  rw [Real.arcsin_sin hlo hhi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  linarith

theorem exp_distance_le (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ))‖ ≤ |x-y| := by
  have hf : Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ)) =
      Complex.exp (Complex.I*(y : ℂ)) *
        (Complex.exp (Complex.I*((x-y : ℝ) : ℂ))-1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hf, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem relative_principal_angle {lam z : ℂ} (hlam : ‖lam‖ = 1) (hz : ‖z‖ = 1)
    (hnear : ‖lam-z‖ ≤ (1/2 : ℝ)) :
    lam = z*Complex.exp (Complex.I*(Complex.arg (lam/z) : ℂ)) ∧
      |Complex.arg (lam/z)| ≤ (21/20 : ℝ)*‖lam-z‖ := by
  have hz0 : z ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hz
    norm_num at hz
  have hr : ‖lam/z‖ = 1 := by rw [norm_div, hlam, hz, div_one]
  have hd : ‖lam/z-1‖ = ‖lam-z‖ := by
    rw [div_sub_one hz0, norm_div, hz, div_one]
  constructor
  · rw [exp_arg_of_norm_one hr]
    field_simp
  · have h := principal_angle_bound hr (by rw [hd]; exact hnear)
    simpa only [hd] using h

theorem centered_square_le (θ : Fin 3 → ℝ) (i : Fin 3) :
    (θ i-(∑ j, θ j)/3)^2 ≤ (2/3 : ℝ)*∑ j, (θ j)^2 := by
  simp only [Fin.sum_univ_three]
  fin_cases i
  · change (θ 0-(θ 0+θ 1+θ 2)/3)^2 ≤ (2/3 : ℝ)*(θ 0^2+θ 1^2+θ 2^2)
    nlinarith [sq_nonneg (θ 0+θ 1+θ 2), sq_nonneg (θ 1-θ 2)]
  · change (θ 1-(θ 0+θ 1+θ 2)/3)^2 ≤ (2/3 : ℝ)*(θ 0^2+θ 1^2+θ 2^2)
    nlinarith [sq_nonneg (θ 0+θ 1+θ 2), sq_nonneg (θ 0-θ 2)]
  · change (θ 2-(θ 0+θ 1+θ 2)/3)^2 ≤ (2/3 : ℝ)*(θ 0^2+θ 1^2+θ 2^2)
    nlinarith [sq_nonneg (θ 0+θ 1+θ 2), sq_nonneg (θ 0-θ 1)]

/-- Three unit phases whose product is one admit a common exact cube-root
phase within the required qutrit operator-norm bound. -/
theorem exists_cube_root_near_triple (lam : Fin 3 → ℂ)
    (hunit : ∀ i, ‖lam i‖ = 1) (hprod : ∏ i, lam i = 1)
    (z : ℂ) (hz : ‖z‖ = 1) {b : ℝ} (hb : 0 ≤ b)
    (hsmall : 3*b^2 < (1/4 : ℝ))
    (henergy : ∑ i, ‖lam i-z‖^2 ≤ 3*b^2) :
    ∃ q : ℂ, q^3 = 1 ∧ ∀ i, ‖lam i-q‖ ≤ (3/2 : ℝ)*b := by
  classical
  let θ : Fin 3 → ℝ := fun i => Complex.arg (lam i/z)
  let m : ℝ := (∑ i, θ i)/3
  have hnear (i : Fin 3) : ‖lam i-z‖ ≤ (1/2 : ℝ) := by
    have hi : ‖lam i-z‖^2 ≤ ∑ j, ‖lam j-z‖^2 :=
      single_le_sum (fun j _ => sq_nonneg ‖lam j-z‖) (mem_univ i)
    nlinarith [norm_nonneg (lam i-z)]
  have hangle (i : Fin 3) :
      lam i = z*Complex.exp (Complex.I*(θ i : ℂ)) ∧
        |θ i| ≤ (21/20 : ℝ)*‖lam i-z‖ :=
    relative_principal_angle (hunit i) hz (hnear i)
  have hangle_sq (i : Fin 3) :
      (θ i)^2 ≤ (21/20 : ℝ)^2*‖lam i-z‖^2 := by
    have h := (sq_le_sq₀ (abs_nonneg (θ i))
      (by positivity : 0 ≤ (21/20 : ℝ)*‖lam i-z‖)).mpr (hangle i).2
    simpa only [sq_abs, mul_pow] using h
  have hsum : ∑ i, (θ i)^2 ≤ (1323/400 : ℝ)*b^2 := by
    calc
      ∑ i, (θ i)^2 ≤ ∑ i, (21/20 : ℝ)^2*‖lam i-z‖^2 :=
        sum_le_sum (fun i _ => hangle_sq i)
      _ = (21/20 : ℝ)^2*∑ i, ‖lam i-z‖^2 := (mul_sum ..).symm
      _ ≤ (21/20 : ℝ)^2*(3*b^2) := mul_le_mul_of_nonneg_left henergy (sq_nonneg _)
      _ = _ := by ring
  have hcenter (i : Fin 3) : |θ i-m| ≤ (3/2 : ℝ)*b := by
    have hsq := centered_square_le θ i
    change (θ i-m)^2 ≤ (2/3 : ℝ)*∑ j, (θ j)^2 at hsq
    have habs : |θ i-m|^2 = (θ i-m)^2 := sq_abs _
    nlinarith [abs_nonneg (θ i-m), sq_nonneg b]
  let q : ℂ := z*Complex.exp (Complex.I*(m : ℂ))
  refine ⟨q,?_,fun i => ?_⟩
  · have hp : ∏ i, lam i = z^3 * Complex.exp (Complex.I*((∑ i, θ i : ℝ) : ℂ)) := by
      simp_rw [(hangle _).1]
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Complex.exp_sum]
      congr 2
      rw [Complex.ofReal_sum, mul_sum]
    have hm : (3 : ℂ)*(Complex.I*(m : ℂ)) =
        Complex.I*((∑ i, θ i : ℝ) : ℂ) := by
      dsimp only [m]
      push_cast
      ring
    dsimp only [q]
    rw [mul_pow, ← Complex.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [hm, ← hp, hprod]
  · change ‖lam i-z*Complex.exp (Complex.I*(m : ℂ))‖ ≤ _
    rw [(hangle i).1, ← mul_sub, norm_mul, hz, one_mul]
    exact (exp_distance_le (θ i) m).trans (hcenter i)

end
end AME113Results.QutritPrincipalAngle
