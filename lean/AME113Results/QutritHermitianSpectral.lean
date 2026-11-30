import AME113Results.QutritGramCenter
import AME113Results.QutritSpectralBounds
import AME113Results.QutritDeterminantZero

/-! Hermitian spectral directions are realized as actual three-by-three matrices. -/

namespace AME113Results.QutritHermitianSpectral

open QutritHermitianCoordinates QutritGramCenter ParentGramTensor ParentCommutatorGram
open QutritSpectralBounds Finset
open OpenQuantumProblem35 SixSiteCuts
open scoped BigOperators Matrix ComplexOrder

noncomputable section

/-- A real coordinate vector interpreted as a Hermitian qutrit matrix. -/
def realMatrix (u : Idx → ℝ) : QMat :=
  coordinateMatrix (basisChange *ᵥ (fun p => (u p : ℂ)))

theorem realMatrix_hermitian (u : Idx → ℝ) : (realMatrix u).IsHermitian :=
  real_coordinates_hermitian u

theorem trace_adjoint_pair (X Y : QMat) :
    Matrix.trace (Xᴴ*Y) = star (matrixVector X) ⬝ᵥ matrixVector Y := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, matrixVector, Pi.star_apply, Fintype.sum_prod_type]
  exact sum_comm

/-- The real-coordinate construction preserves the exact Hilbert--Schmidt pairing. -/
theorem realMatrix_trace_pair (u v : Idx → ℝ) :
    Matrix.trace (realMatrix u*realMatrix v) = (∑ p, u p*v p : ℝ) := by
  rw [← (realMatrix_hermitian u).eq, trace_adjoint_pair]
  change star (basisChange *ᵥ (fun p => (u p : ℂ))) ⬝ᵥ
    (basisChange *ᵥ (fun p => (v p : ℂ))) = _
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    basisChange_star_mul, Matrix.vecMul_one]
  simp [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

theorem identity_vector_trace (X : QMat) :
    identityVector ⬝ᵥ matrixVector X = Matrix.trace X := by
  simp [identityVector, matrixVector, dotProduct, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.trace]

/-- Fixing identity and Hermiticity force trace preservation of the actual action. -/
theorem trace_action (M : SuperMat) (hM : M.IsHermitian)
    (hfixed : M *ᵥ identityVector = identityVector) (X : QMat) :
    Matrix.trace (coordinateMatrix (M *ᵥ matrixVector X)) = Matrix.trace X := by
  have hleft : identityVector ᵥ* M = identityVector := by
    have h := congrArg (fun x : Idx → ℂ => star x) hfixed
    simpa only [Matrix.star_mulVec, identityVector_star, hM.eq] using h
  rw [← identity_vector_trace, matrixVector_coordinateMatrix, Matrix.dotProduct_mulVec,
    hleft, identity_vector_trace]

theorem centered_trace_action (M : SuperMat) (hM : M.IsHermitian)
    (hfixed : M *ᵥ identityVector = identityVector) (X : QMat) :
    Matrix.trace (coordinateMatrix ((M-identityProjection) *ᵥ matrixVector X)) = 0 := by
  have he : coordinateMatrix ((M-identityProjection) *ᵥ matrixVector X) =
      coordinateMatrix (M *ᵥ matrixVector X)-coordinateMatrix (identityProjection *ᵥ matrixVector X) := by
    ext a b
    simp [coordinateMatrix, Matrix.sub_mulVec]
  rw [he, Matrix.trace_sub, trace_action M hM hfixed X, identityProjection_action,
    Matrix.trace_smul, Matrix.trace_one]
  norm_num

/-- A real Gram eigenvector is an actual Hermitian matrix eigenvector. -/
theorem realMatrix_eigenvector (M : SuperMat) (hpres : PreservesHermitian M)
    (u : Idx → ℝ) (ev : ℝ) (hu : realRepresentative M *ᵥ u = ev • u) :
    M *ᵥ matrixVector (realMatrix u) = (ev : ℂ) • matrixVector (realMatrix u) := by
  have hc : (realRepresentative M).map Complex.ofReal *ᵥ (fun p => (u p : ℂ)) =
      (ev : ℂ) • (fun p => (u p : ℂ)) := by
    ext p
    have h := congrArg Complex.ofReal (congrFun hu p)
    simpa [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul] using h
  rw [realRepresentative_cast M hpres] at hc
  have h := congrArg (fun x : Idx → ℂ => basisChange *ᵥ x) hc
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h
  have hm : basisChange * (basisChangeᴴ * M * basisChange) = M*basisChange := by
    simp only [← Matrix.mul_assoc, basisChange_mul_star, Matrix.one_mul]
  rw [hm, ← Matrix.mulVec_mulVec] at h
  exact h

/-- A nonzero centered eigenvalue has an actually traceless Hermitian eigenmatrix. -/
theorem centered_eigenmatrix_trace (M : SuperMat) (hM : M.IsHermitian)
    (hfixed : M *ᵥ identityVector = identityVector) (hpres : PreservesHermitian M)
    (u : Idx → ℝ) (ev : ℝ) (hev : ev ≠ 0)
    (hu : realRepresentative (M-identityProjection) *ᵥ u = ev • u) :
    Matrix.trace (realMatrix u) = 0 := by
  have he := realMatrix_eigenvector (M-identityProjection) (centered_preservesHermitian M hpres) u ev hu
  have ht := congrArg (fun x : Idx → ℂ => Matrix.trace (coordinateMatrix x)) he
  rw [centered_trace_action M hM hfixed] at ht
  have hs : coordinateMatrix ((ev : ℂ) • matrixVector (realMatrix u)) = (ev : ℂ) • realMatrix u := rfl
  rw [hs, Matrix.trace_smul] at ht
  have hne : (ev : ℂ) ≠ 0 := by exact_mod_cast hev
  exact (mul_eq_zero.mp ht.symm).resolve_left hne

end
end AME113Results.QutritHermitianSpectral
