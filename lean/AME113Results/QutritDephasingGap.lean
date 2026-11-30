import AME113Results.QutritCommutatorPlane
import AME113Results.QutritDeterminantZero
import AME113Results.QutritTopRay

/-! The quantitative diagonal-plane gap of an actual determinant-zero qutrit. -/

namespace AME113Results.QutritDephasingGap

open QutritHermitianCoordinates QutritGramDirichlet QutritCommutatorPlane Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

theorem unit_eigenvalue_gap (ev : Fin 3 → ℝ)
    (hsum : ∑ i, ev i = 0) (hsq : ∑ i, (ev i)^2 = 1)
    (hprod : ∏ i, ev i = 0) (i j : Fin 3) (hij : i ≠ j) :
    (1/2 : ℝ) ≤ (ev i-ev j)^2 := by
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

theorem commutatorEnergy_unitary_conjugate (U : Matrix.unitaryGroup (Fin 3) ℂ) (X Y : QMat) :
    commutatorEnergy ((U : QMat)*X*(U : QMat)ᴴ) ((U : QMat)*Y*(U : QMat)ᴴ) =
      commutatorEnergy X Y := by
  have hu : (U : QMat)ᴴ*(U : QMat) = 1 := Unitary.coe_star_mul_self U
  have hc : commutator ((U : QMat)*X*(U : QMat)ᴴ) ((U : QMat)*Y*(U : QMat)ᴴ) =
      (U : QMat)*commutator X Y*(U : QMat)ᴴ := by
    unfold QutritGramDirichlet.commutator
    calc
      _ = (U : QMat)*X*((U : QMat)ᴴ*(U : QMat))*Y*(U : QMat)ᴴ -
          (U : QMat)*Y*((U : QMat)ᴴ*(U : QMat))*X*(U : QMat)ᴴ := by noncomm_ring
      _ = _ := by rw [hu]; noncomm_ring
  have hf (A : QMat) : (((U : QMat)*A*(U : QMat)ᴴ)ᴴ)*((U : QMat)*A*(U : QMat)ᴴ) =
      (U : QMat)*(Aᴴ*A)*(U : QMat)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U : QMat)*Aᴴ*((U : QMat)ᴴ*(U : QMat))*A*(U : QMat)ᴴ := by noncomm_ring
      _ = _ := by rw [hu]; noncomm_ring
  unfold commutatorEnergy
  rw [hc, hf, QutritTopRay.trace_unitary_conjugate]

def offDiagonalEnergy (U : Matrix.unitaryGroup (Fin 3) ℂ) (X : QMat) : ℝ :=
  ∑ a, ∑ b, if a = b then 0 else ‖((U : QMat)ᴴ*X*(U : QMat)) a b‖^2

theorem spectral_commutator_energy (Z : QMat) (hZ : Z.IsHermitian) (X : QMat) :
    commutatorEnergy Z X =
      ∑ i, ∑ j, (hZ.eigenvalues i-hZ.eigenvalues j)^2*
        ‖((hZ.eigenvectorUnitary : QMat)ᴴ*X*(hZ.eigenvectorUnitary : QMat)) i j‖^2 := by
  let U := hZ.eigenvectorUnitary
  let Y : QMat := (U : QMat)ᴴ*X*(U : QMat)
  let D : QMat := Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ))
  have hu : (U : QMat)*(U : QMat)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hz : (U : QMat)*D*(U : QMat)ᴴ = Z := by
    simpa [U,D,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hZ.spectral_theorem.symm
  have hx : (U : QMat)*Y*(U : QMat)ᴴ = X := by
    calc
      _ = ((U : QMat)*(U : QMat)ᴴ)*X*((U : QMat)*(U : QMat)ᴴ) := by unfold Y; noncomm_ring
      _ = _ := by rw [hu]; simp
  have he : commutatorEnergy Z X = commutatorEnergy D Y := by
    calc
      _ = commutatorEnergy ((U : QMat)*D*(U : QMat)ᴴ) ((U : QMat)*Y*(U : QMat)ᴴ) := by rw [hz,hx]
      _ = _ := commutatorEnergy_unitary_conjugate U D Y
  rw [he, commutatorEnergy_entries]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hc : commutator D Y i j = ((hZ.eigenvalues i-hZ.eigenvalues j : ℝ) : ℂ)*Y i j := by
    simp only [QutritGramDirichlet.commutator, D, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Complex.ofReal_sub]
    ring
  rw [hc, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The actual eigenspace of a unit traceless determinant-zero qutrit controls
all of the off-diagonal Hilbert--Schmidt mass by a gap of one half. -/
theorem dephasing_gap (Z : QMat) (hZ : Z.IsHermitian)
    (htrace : Matrix.trace Z = 0) (hsquare : Matrix.trace (Z*Z) = 1)
    (hdet : Matrix.det Z = 0) (X : QMat) :
    (1/2 : ℝ)*offDiagonalEnergy hZ.eigenvectorUnitary X ≤ commutatorEnergy Z X := by
  have hsum : ∑ i, hZ.eigenvalues i = 0 := by
    rw [hZ.trace_eq_sum_eigenvalues] at htrace
    have h := congrArg Complex.re htrace
    simpa using h
  have hsq : ∑ i, (hZ.eigenvalues i)^2 = 1 := by
    rw [← QutritTopRay.trace_square_eigenvalues Z hZ, hsquare]
    norm_num
  have hprod : ∏ i, hZ.eigenvalues i = 0 := by
    rw [hZ.det_eq_prod_eigenvalues] at hdet
    have hr := congrArg Complex.re hdet
    simpa [Fin.prod_univ_three, RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.mul_im] using hr
  rw [spectral_commutator_energy Z hZ X]
  simp only [offDiagonalEnergy, mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · simp [hij]
  · rw [if_neg hij]
    exact mul_le_mul_of_nonneg_right (unit_eigenvalue_gap hZ.eigenvalues hsum hsq hprod i j hij)
      (sq_nonneg _)

end
end AME113Results.QutritDephasingGap
