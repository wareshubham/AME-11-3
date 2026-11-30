import AME113Results.QutritRayGeometry

/-! Exact Frobenius and operator-norm comparisons on qutrit matrices. -/
namespace AME113Results.QutritFrobenius

open QutritTopRay QutritRayGeometry Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

def frobSq (A : QutritMatrix) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

theorem frobSq_nonneg (A : QutritMatrix) : 0 ≤ frobSq A := by
  unfold frobSq
  positivity

theorem frobSq_trace (A : QutritMatrix) : frobSq A = (Matrix.trace (Aᴴ*A)).re := by
  simp only [frobSq,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have h := Complex.mul_conj' (A j i)
  have hr := congrArg Complex.re h
  simpa [← Complex.ofReal_pow, mul_comm] using hr.symm

theorem hermitian_norm (A : QutritMatrix) (hA : A.IsHermitian) :
    ‖A‖ = ‖fun i => (hA.eigenvalues i : ℂ)‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  change ‖(hA.eigenvectorUnitary : QutritMatrix)*
    Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))*(hA.eigenvectorUnitary : QutritMatrix)ᴴ‖ = _
  rw [norm_unitary_conjugate,Matrix.l2_opNorm_diagonal]

theorem posSemidef_norm_le_trace (A : QutritMatrix) (hA : A.PosSemidef) :
    ‖A‖ ≤ (Matrix.trace A).re := by
  have htrace : (Matrix.trace A).re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [hermitian_norm A hA.isHermitian,htrace]
  apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (mem_univ i)

theorem opNorm_sq_le_frobSq (A : QutritMatrix) : ‖A‖^2 ≤ frobSq A := by
  rw [frobSq_trace]
  have h := posSemidef_norm_le_trace (Aᴴ*A) (Matrix.posSemidef_conjTranspose_mul_self A)
  simpa only [← Matrix.star_eq_conjTranspose,CStarRing.norm_star_mul_self,pow_two] using h

theorem frobSq_le_three_opNorm_sq (A : QutritMatrix) : frobSq A ≤ 3*‖A‖^2 := by
  have hc (j : Fin 3) : ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
    have h := act_norm_le A (basisVector j)
    rw [basisVector_norm,mul_one] at h
    have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    rw [EuclideanSpace.norm_sq_eq] at hs
    simpa only [act_basisVector] using hs
  unfold frobSq
  rw [sum_comm]
  calc
    (∑ j, ∑ i, ‖A i j‖^2) ≤ ∑ _j : Fin 3, ‖A‖^2 := sum_le_sum fun j _ => hc j
    _ = 3*‖A‖^2 := by simp

theorem opNorm_le_of_frobSq_le (A : QutritMatrix) (t : ℝ) (ht : 0 ≤ t)
    (hA : frobSq A ≤ t^2) : ‖A‖ ≤ t :=
  (sq_le_sq₀ (norm_nonneg A) ht).mp ((opNorm_sq_le_frobSq A).trans hA)

theorem frobSq_unitary_conjugate (U : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    frobSq ((U : QutritMatrix)*A*(U : QutritMatrix)ᴴ) = frobSq A := by
  have hu : (U : QutritMatrix)ᴴ*(U : QutritMatrix) = 1 := Unitary.coe_star_mul_self U
  rw [frobSq_trace,frobSq_trace]
  have he : ((U : QutritMatrix)*A*(U : QutritMatrix)ᴴ)ᴴ*
      ((U : QutritMatrix)*A*(U : QutritMatrix)ᴴ) =
      (U : QutritMatrix)*(Aᴴ*A)*(U : QutritMatrix)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = (U : QutritMatrix)*Aᴴ*((U : QutritMatrix)ᴴ*(U : QutritMatrix))*A*(U : QutritMatrix)ᴴ := by noncomm_ring
      _ = _ := by rw [hu]; noncomm_ring
  rw [he,trace_unitary_conjugate]

theorem frobSq_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    frobSq (U : QutritMatrix) = 3 := by
  rw [frobSq_trace,show (U : QutritMatrix)ᴴ*(U : QutritMatrix) = 1 from Unitary.coe_star_mul_self U]
  norm_num

end
end AME113Results.QutritFrobenius
