import AME113Results.QutritHermitianSpectral

/-!
# The actual two-dimensional Hermitian spectral plane

A positive trace-two physical Gram determines two orthonormal traceless
Hermitian eigenmatrices. Its second eigenvalue has the exact deficit lower
bound. The determinant-zero direction is then constructed by the intermediate
value theorem, not supplied as a premise.
-/

namespace AME113Results.QutritCartanPlane

open QutritHermitianCoordinates QutritGramCenter QutritHermitianSpectral
open ParentGramTensor ParentCommutatorGram QutritSpectralBounds Finset
open OpenQuantumProblem35 SixSiteCuts
open scoped BigOperators Matrix ComplexOrder

noncomputable section

structure SpectralPair (M : SuperMat) (δ : ℝ) where
  X : QMat
  Y : QMat
  l₀ : ℝ
  l₁ : ℝ
  X_hermitian : X.IsHermitian
  Y_hermitian : Y.IsHermitian
  trace_X : Matrix.trace X = 0
  trace_Y : Matrix.trace Y = 0
  square_X : Matrix.trace (X*X) = 1
  square_Y : Matrix.trace (Y*Y) = 1
  orthogonal : Matrix.trace (X*Y) = 0
  eigen_X : M *ᵥ matrixVector X = (l₀ : ℂ) • matrixVector X
  eigen_Y : M *ᵥ matrixVector Y = (l₁ : ℂ) • matrixVector Y
  ordered : l₁ ≤ l₀
  lower : 1-δ ≤ l₁

def eigenMatrix (R : Matrix Idx Idx ℝ) (hR : R.IsHermitian) (j : Idx) : QMat :=
  realMatrix (fun p => hR.eigenvectorBasis j p)

theorem eigenMatrix_pair (R : Matrix Idx Idx ℝ) (hR : R.IsHermitian) (i j : Idx) :
    Matrix.trace (eigenMatrix R hR i * eigenMatrix R hR j) = if i = j then 1 else 0 := by
  rw [eigenMatrix, eigenMatrix, realMatrix_trace_pair]
  have h : (∑ p, hR.eigenvectorBasis i p*hR.eigenvectorBasis j p) = if i = j then 1 else 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      hR.eigenvectorBasis.inner_eq_ite i j
  rw [h]
  split_ifs <;> norm_num

/-- The top-two Hermitian plane is constructed from the actual AME state. -/
theorem physical_spectral_pair {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (hδ : gramDeficit ψ B i hi < 1) :
    Nonempty (SpectralPair (centeredParentGram ψ B i hi) (gramDeficit ψ B i hi)) := by
  let R := realCenteredParentGram ψ B i hi
  have hR : R.PosSemidef := realCenteredParentGram_positive hψ B i hi
  obtain ⟨a,b,hab,horder,-,hlower⟩ := exists_two_leading R hR
    (realCenteredParentGram_contraction hψ B i hi) (realCenteredParentGram_trace hψ B i hi)
  have hl : 1-gramDeficit ψ B i hi ≤ hR.isHermitian.eigenvalues b := by
    simpa only [R, realCenteredParentGram_deficit hψ B i hi] using hlower
  have hposb : 0 < hR.isHermitian.eigenvalues b := by linarith
  have hposa : 0 < hR.isHermitian.eigenvalues a := hposb.trans_le horder
  have he (j : Idx) : realRepresentative (centeredParentGram ψ B i hi) *ᵥ
      (fun p => hR.isHermitian.eigenvectorBasis j p) =
      hR.isHermitian.eigenvalues j • (fun p => hR.isHermitian.eigenvectorBasis j p) :=
    hR.isHermitian.mulVec_eigenvectorBasis j
  refine ⟨{
    X := eigenMatrix R hR.isHermitian a
    Y := eigenMatrix R hR.isHermitian b
    l₀ := hR.isHermitian.eigenvalues a
    l₁ := hR.isHermitian.eigenvalues b
    X_hermitian := realMatrix_hermitian _
    Y_hermitian := realMatrix_hermitian _
    trace_X := ?_
    trace_Y := ?_
    square_X := ?_
    square_Y := ?_
    orthogonal := ?_
    eigen_X := ?_
    eigen_Y := ?_
    ordered := horder
    lower := hl }⟩
  · exact centered_eigenmatrix_trace _ (parentGram_posSemidef ψ B i hi).isHermitian
      (parentGram_fixes_identity hψ B i hi) (parentGram_preservesHermitian ψ B i hi)
      _ _ hposa.ne' (he a)
  · exact centered_eigenmatrix_trace _ (parentGram_posSemidef ψ B i hi).isHermitian
      (parentGram_fixes_identity hψ B i hi) (parentGram_preservesHermitian ψ B i hi)
      _ _ hposb.ne' (he b)
  · simpa using eigenMatrix_pair R hR.isHermitian a a
  · simpa using eigenMatrix_pair R hR.isHermitian b b
  · simpa only [if_neg hab] using eigenMatrix_pair R hR.isHermitian a b
  · exact realMatrix_eigenvector _ (centeredParentGram_preserves ψ B i hi) _ _ (he a)
  · exact realMatrix_eigenvector _ (centeredParentGram_preserves ψ B i hi) _ _ (he b)

/-- The normalized determinant-zero direction is now obtained from the actual
Hermitian plane. The retained coefficients identify its precise spectral span. -/
theorem SpectralPair.determinant_zero_direction {M : SuperMat} {δ : ℝ} (P : SpectralPair M δ) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧
      let Z := (a : ℂ) • P.X + (b : ℂ) • P.Y
      Z.IsHermitian ∧ Matrix.trace Z = 0 ∧ Matrix.trace (Z*Z) = 1 ∧ Matrix.det Z = 0 := by
  obtain ⟨a,b,hab,hdet⟩ := QutritDeterminantZero.exists_unit_circle_det_zero
    P.X P.Y P.X_hermitian.eq P.Y_hermitian.eq
  refine ⟨a,b,hab,?_,?_,?_,hdet⟩
  · exact (P.X_hermitian.smul (show IsSelfAdjoint (a : ℂ) from Complex.conj_ofReal a)).add
      (P.Y_hermitian.smul (show IsSelfAdjoint (b : ℂ) from Complex.conj_ofReal b))
  · simp [Matrix.trace_add, Matrix.trace_smul, P.trace_X, P.trace_Y]
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, P.square_X, P.square_Y,
      P.orthogonal, Matrix.trace_mul_comm P.Y P.X, smul_eq_mul, mul_zero, mul_one,
      add_zero, zero_add]
    have h := congrArg Complex.ofReal hab
    simpa [Complex.ofReal_add, Complex.ofReal_pow, pow_two] using h

end
end AME113Results.QutritCartanPlane
