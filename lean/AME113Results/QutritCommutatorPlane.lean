import AME113Results.QutritGramDirichlet
import AME113Results.TwoDirectionEnergy

/-! The top-two plane estimate for actual qutrit commutators. -/

namespace AME113Results.QutritCommutatorPlane

open QutritHermitianCoordinates QutritGramDirichlet TwoDirectionEnergy Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

/-- Entrywise Hilbert--Schmidt expression for the actual commutator energy. -/
theorem commutatorEnergy_entries (X Y : QMat) :
    commutatorEnergy X Y = ∑ a, ∑ b, ‖commutator X Y a b‖^2 := by
  simp only [commutatorEnergy, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change ((starRingEnd ℂ) (commutator X Y a b)*commutator X Y a b).re = _
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A unit real linear combination satisfies the exact squared-norm Bessel bound. -/
theorem complex_two_term_bound (a b : ℝ) (hab : a^2+b^2 = 1) (z w : ℂ) :
    ‖(a : ℂ)*z+(b : ℂ)*w‖^2 ≤ ‖z‖^2+‖w‖^2 := by
  have hid : ‖(a : ℂ)*z+(b : ℂ)*w‖^2 + ‖(b : ℂ)*z-(a : ℂ)*w‖^2 =
      (a^2+b^2)*(‖z‖^2+‖w‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  rw [hab, one_mul] at hid
  nlinarith [sq_nonneg ‖(b : ℂ)*z-(a : ℂ)*w‖]

theorem commutator_linear_combination (a b : ℝ) (X Y Z : QMat) :
    commutator ((a : ℂ) • X+(b : ℂ) • Y) Z =
      (a : ℂ) • commutator X Z+(b : ℂ) • commutator Y Z := by
  simp only [QutritGramDirichlet.commutator, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub]
  abel

theorem commutatorEnergy_plane (a b : ℝ) (hab : a^2+b^2 = 1) (X Y Z : QMat) :
    commutatorEnergy ((a : ℂ) • X+(b : ℂ) • Y) Z ≤
      commutatorEnergy X Z+commutatorEnergy Y Z := by
  simp only [commutatorEnergy_entries, commutator_linear_combination,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum (fun j _ => complex_two_term_bound a b hab _ _)

theorem commutatorEnergy_smul (a : ℝ) (X Y : QMat) :
    commutatorEnergy ((a : ℂ) • X) Y = a^2*commutatorEnergy X Y := by
  have hc : commutator ((a : ℂ) • X) Y = (a : ℂ) • commutator X Y := by
    simp [QutritGramDirichlet.commutator, smul_sub]
  rw [commutatorEnergy_entries, commutatorEnergy_entries, hc]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [mul_sum]

theorem commutatorEnergy_first (a b : ℝ) (X Y : QMat) :
    commutatorEnergy ((a : ℂ) • X+(b : ℂ) • Y) X = b^2*commutatorEnergy X Y := by
  have hc : commutator ((a : ℂ) • X+(b : ℂ) • Y) X = commutator ((b : ℂ) • Y) X := by
    rw [commutator_linear_combination]
    simp [QutritGramDirichlet.commutator, smul_sub]
  change (Matrix.trace ((commutator _ _)ᴴ*commutator _ _)).re = _
  rw [hc]
  change commutatorEnergy ((b : ℂ) • Y) X = _
  rw [commutatorEnergy_smul, commutatorEnergy_symm Y X]

theorem commutatorEnergy_second (a b : ℝ) (X Y : QMat) :
    commutatorEnergy ((a : ℂ) • X+(b : ℂ) • Y) Y = a^2*commutatorEnergy X Y := by
  have hc : commutator ((a : ℂ) • X+(b : ℂ) • Y) Y = commutator ((a : ℂ) • X) Y := by
    rw [commutator_linear_combination]
    simp [QutritGramDirichlet.commutator, smul_sub]
  change (Matrix.trace ((commutator _ _)ᴴ*commutator _ _)).re = _
  rw [hc]
  change commutatorEnergy ((a : ℂ) • X) Y = _
  rw [commutatorEnergy_smul]

/-- The factor-two weighted energy estimate now holds for actual matrices. -/
theorem weighted_plane_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (X : ι → QMat) (p q : ι) (hpq : p ≠ q)
    (hw : ∀ i, 0 ≤ w i) (horder : w q ≤ w p)
    (a b : ℝ) (hab : a^2+b^2 = 1) :
    2*w q*(∑ i, w i*commutatorEnergy ((a : ℂ) • X p+(b : ℂ) • X q) (X i)) ≤
      ∑ i, ∑ j, w i*w j*commutatorEnergy (X i) (X j) := by
  apply leading_plane_bound w (fun i j => commutatorEnergy (X i) (X j))
    (fun i => commutatorEnergy ((a : ℂ) • X p+(b : ℂ) • X q) (X i)) p q hpq a b hab hw horder
  · exact fun i j => commutatorEnergy_nonneg _ _
  · exact fun i j => commutatorEnergy_symm _ _
  · exact fun i => commutatorEnergy_self _
  · exact commutatorEnergy_first a b _ _
  · exact commutatorEnergy_second a b _ _
  · exact fun i _ _ => commutatorEnergy_plane a b hab _ _ _

end
end AME113Results.QutritCommutatorPlane
