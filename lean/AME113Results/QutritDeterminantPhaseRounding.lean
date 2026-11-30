import AME113Results.QutritUnitarySpectral
import AME113Results.QutritPrincipalAngle
import AME113Results.ProductUnitaryDeterminant

/-!
# Determinant-one qutrit unitary phase correction

This result starts with the actual unitary matrix and normalized
Hilbert--Schmidt bound. Its eigenbasis, principal angles, and exact
cube-root correction are derived within the proof.
-/

namespace AME113Results.QutritDeterminantPhaseRounding

open QutritUnitarySpectral QutritPrincipalAngle Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

theorem unit_triple_energy (d : Fin 3 → ℂ) (hd : ∀ i, ‖d i‖ = 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ∑ i, ‖d i-z‖^2 = 6-2*((∑ i, d i)*starRingEnd ℂ z).re := by
  have hi (i : Fin 3) : ‖d i-z‖^2 = 2-2*(d i*starRingEnd ℂ z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hd, hz]
    ring
  simp_rw [hi]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← mul_sum, ← Complex.re_sum, ← sum_mul]
  norm_num

theorem exists_scalar_cube_root (L : Matrix.unitaryGroup (Fin 3) ℂ)
    (hdet : Matrix.det (L : QMat) = 1) (z : ℂ) (hz : ‖z‖ = 1)
    {b : ℝ} (hb : 0 ≤ b) (hsmall : 3*b^2 < (1/4 : ℝ))
    (hHS : (Matrix.trace (((L : QMat)-z • (1 : QMat))ᴴ *
      ((L : QMat)-z • (1 : QMat)))).re ≤ 3*b^2) :
    ∃ q : ℂ, q^3 = 1 ∧ ‖(L : QMat)-q • (1 : QMat)‖ ≤ (3/2 : ℝ)*b := by
  obtain ⟨U,d,hL,hd⟩ := exists_unitary_diagonalization L
  have hp : ∏ i, d i = 1 := by
    rw [hL, determinant_diagonal_conjugate] at hdet
    exact hdet
  have he : ∑ i, ‖d i-z‖^2 ≤ 3*b^2 := by
    rw [hL, diagonal_conjugate_difference, diagonal_conjugate_trace_square] at hHS
    exact hHS
  obtain ⟨q,hq,hclose⟩ := exists_cube_root_near_triple d hd hp z hz hb hsmall he
  refine ⟨q,hq,?_⟩
  rw [hL, diagonal_conjugate_difference, QutritTopRay.norm_unitary_conjugate,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (3/2 : ℝ)*b)).mpr hclose

/-- A large actual normalized trace supplies the unit scalar and the
Hilbert--Schmidt estimate; no scalar phase is an input hypothesis. -/
theorem exists_scalar_cube_root_of_trace (L : Matrix.unitaryGroup (Fin 3) ℂ)
    (hdet : Matrix.det (L : QMat) = 1) {s : ℝ} (hs : 0 ≤ s)
    (hsmall : 12*s^2 < (1/4 : ℝ))
    (htrace : 1-2*s^2 ≤ ‖Matrix.trace (L : QMat)/3‖) :
    ∃ q : ℂ, q^3 = 1 ∧ ‖(L : QMat)-q • (1 : QMat)‖ ≤ 3*s := by
  let τ : ℂ := Matrix.trace (L : QMat)/3
  have hτpos : 0 < ‖τ‖ := by
    change 1-2*s^2 ≤ ‖τ‖ at htrace
    nlinarith [sq_nonneg s]
  have hτreal : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hτpos
  let z : ℂ := τ/(‖τ‖ : ℂ)
  have hz : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτpos,
      div_self (ne_of_gt hτpos)]
  have hτmul : τ*starRingEnd ℂ z = (‖τ‖ : ℂ) := by
    dsimp only [z]
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    field_simp
  obtain ⟨U,d,hL,hd⟩ := exists_unitary_diagonalization L
  have hsum : ∑ i, d i = 3*τ := by
    have ht : Matrix.trace (L : QMat) = ∑ i, d i := by
      rw [hL, QutritTopRay.trace_unitary_conjugate, Matrix.trace_diagonal]
    dsimp only [τ]
    rw [← ht]
    ring
  have he : ∑ i, ‖d i-z‖^2 = 6*(1-‖τ‖) := by
    rw [unit_triple_energy d hd z hz, hsum, mul_assoc, hτmul]
    norm_num
    ring
  have hHS : (Matrix.trace (((L : QMat)-z • (1 : QMat))ᴴ *
      ((L : QMat)-z • (1 : QMat)))).re ≤ 3*(2*s)^2 := by
    rw [hL, diagonal_conjugate_difference, diagonal_conjugate_trace_square, he]
    change 1-2*s^2 ≤ ‖τ‖ at htrace
    nlinarith
  obtain ⟨q,hq,hclose⟩ := exists_scalar_cube_root L hdet z hz
    (by positivity : 0 ≤ 2*s) (by nlinarith : 3*(2*s)^2 < (1/4 : ℝ)) hHS
  refine ⟨q,hq,?_⟩
  nlinarith

theorem exists_commutator_cube_root_of_trace
    (U V : Matrix.unitaryGroup (Fin 3) ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hsmall : 12*s^2 < (1/4 : ℝ))
    (htrace : 1-2*s^2 ≤ ‖Matrix.trace
      ((ProductUnitaryAlgebra.unitaryCommutator U V : Matrix.unitaryGroup (Fin 3) ℂ) : QMat)/3‖) :
    ∃ q : ℂ, q^3 = 1 ∧
      ‖((ProductUnitaryAlgebra.unitaryCommutator U V : Matrix.unitaryGroup (Fin 3) ℂ) : QMat)-
        q • (1 : QMat)‖ ≤ 3*s :=
  exists_scalar_cube_root_of_trace (ProductUnitaryAlgebra.unitaryCommutator U V)
    (ProductUnitaryAlgebra.det_unitaryCommutator U V) hs hsmall htrace

end
end AME113Results.QutritDeterminantPhaseRounding
