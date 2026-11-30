import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# A determinant-zero direction in a Hermitian qutrit plane

The direction is obtained by the intermediate value theorem along the real
unit circle.  The spectral-gap calculation is an exact three-dimensional
polynomial argument, not an assumption about a preferred eigenbasis.
-/

namespace AME113Results.QutritDeterminantZero

open Finset
open scoped BigOperators Matrix

noncomputable section

abbrev QutritMatrix := Matrix (Fin 3) (Fin 3) ℂ

theorem hermitian_det_real (X : QutritMatrix) (hX : Xᴴ = X) :
    (Matrix.det X).im = 0 := by
  have h := congrArg Matrix.det hX
  rw [Matrix.det_conjTranspose] at h
  have hi := congrArg Complex.im h
  change -(Matrix.det X).im = (Matrix.det X).im at hi
  linarith

/-- Every real plane of Hermitian qutrit matrices contains a determinant-zero
linear combination with coefficients on the unit circle. -/
theorem exists_unit_circle_det_zero (X Y : QutritMatrix)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ Matrix.det ((a : ℂ) • X + (b : ℂ) • Y) = 0 := by
  let P : ℝ → QutritMatrix := fun t => (Real.cos t : ℂ) • X + (Real.sin t : ℂ) • Y
  let f : ℝ → ℝ := fun t => (Matrix.det (P t)).re
  have hP (t : ℝ) : (P t)ᴴ = P t := by
    simp only [P, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hY, Complex.star_def, Complex.conj_ofReal]
  have hf : Continuous f := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    exact (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const |>.add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const)
  have hzero : P 0 = X := by simp [P]
  have hpi : P Real.pi = -X := by simp [P]
  have hsign : f Real.pi = -f 0 := by
    simp only [f, hpi, hzero, Matrix.det_neg, Fintype.card_fin]
    norm_num
  have ht : ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, f t = 0 := by
    by_cases h : 0 ≤ f 0
    · apply intermediate_value_Icc' Real.pi_pos.le hf.continuousOn
      rw [hsign]
      exact ⟨neg_nonpos.mpr h, h⟩
    · apply intermediate_value_Icc Real.pi_pos.le hf.continuousOn
      rw [hsign]
      exact ⟨le_of_lt (lt_of_not_ge h), neg_nonneg.mpr (le_of_lt (lt_of_not_ge h))⟩
  obtain ⟨t, -, ht⟩ := ht
  refine ⟨Real.cos t, Real.sin t, ?_, ?_⟩
  · nlinarith [Real.sin_sq_add_cos_sq t]
  · apply Complex.ext
    · exact ht
    · exact hermitian_det_real (P t) (hP t)

/-- A traceless Hermitian three-by-three matrix of squared Hilbert--Schmidt
norm3 and determinant0 has squared pairwise eigenvalue gaps at least3/2. -/
theorem eigenvalue_gap_of_trace_det (ev : Fin 3 → ℝ)
    (hsum : ∑ i, ev i = 0) (hsq : ∑ i, (ev i)^2 = 3)
    (hprod : ∏ i, ev i = 0) (i j : Fin 3) (hij : i ≠ j) :
    (3/2 : ℝ) ≤ (ev i-ev j)^2 := by
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at hsum hsq hprod
  have hz : ev 0 = 0 ∨ ev 1 = 0 ∨ ev 2 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact (mul_eq_zero.mp h).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr h)
  rcases hz with hz | hz | hz
  · have he : ev 2 = -ev 1 := by rw [hz] at hsum; linarith
    fin_cases i <;> fin_cases j <;> simp_all <;> nlinarith
  · have he : ev 2 = -ev 0 := by rw [hz] at hsum; linarith
    fin_cases i <;> fin_cases j <;> simp_all <;> nlinarith
  · have he : ev 1 = -ev 0 := by rw [hz] at hsum; linarith
    fin_cases i <;> fin_cases j <;> simp_all <;> nlinarith

end
end AME113Results.QutritDeterminantZero
