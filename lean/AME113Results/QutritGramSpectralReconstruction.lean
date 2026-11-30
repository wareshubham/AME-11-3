import AME113Results.QutritCartanPlane
import AME113Results.QutritGramDirichlet

/-! The Hermitian eigenmatrices reconstruct the actual matrix-unit Gram. -/

namespace AME113Results.QutritGramSpectralReconstruction

open QutritHermitianCoordinates QutritHermitianSpectral QutritCartanPlane QutritGramDirichlet Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {ι κ ν : Type*}

theorem real_cast_mul [Fintype κ] (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    (A*B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

theorem real_cast_star (A : Matrix ι κ ℝ) :
    Aᴴ.map Complex.ofReal = (A.map Complex.ofReal)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem real_cast_diagonal [DecidableEq ι] (a : ι → ℝ) :
    (Matrix.diagonal a).map Complex.ofReal = Matrix.diagonal (fun i => (a i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

/-- Inverse of the verified unitary coordinate change. -/
theorem realRepresentative_inverse (M : SuperMat) (hpres : PreservesHermitian M) :
    M = basisChange * (realRepresentative M).map Complex.ofReal * basisChangeᴴ := by
  rw [realRepresentative_cast M hpres]
  calc
    M = (basisChange*basisChangeᴴ)*M*(basisChange*basisChangeᴴ) := by
      rw [basisChange_mul_star, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

def eigenFrame (R : Matrix Idx Idx ℝ) (hR : R.IsHermitian) : SuperMat :=
  basisChange * (hR.eigenvectorUnitary : Matrix Idx Idx ℝ).map Complex.ofReal

theorem eigenFrame_apply (R : Matrix Idx Idx ℝ) (hR : R.IsHermitian) (p k : Idx) :
    eigenFrame R hR p k = matrixVector (eigenMatrix R hR k) p := by
  simp [eigenFrame, eigenMatrix, realMatrix, matrixVector, coordinateMatrix,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The spectral Gram reconstructed from Hermitian matrices is its frame-diagonal product. -/
theorem weightedGram_eigenFrame (R : Matrix Idx Idx ℝ) (hR : R.IsHermitian) :
    weightedGram hR.eigenvalues (eigenMatrix R hR) =
      eigenFrame R hR * Matrix.diagonal (fun k => (hR.eigenvalues k : ℂ)) * (eigenFrame R hR)ᴴ := by
  ext p q
  simp only [weightedGram]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, eigenFrame_apply, matrixVector]
  apply sum_congr rfl
  intro k _
  ring

/-- The real spectral theorem reconstructs the original complex Gram exactly. -/
theorem weightedGram_reconstruct (M : SuperMat) (hM : M.IsHermitian)
    (hpres : PreservesHermitian M) :
    let R := realRepresentative M
    let hR := realRepresentative_symmetric M hM hpres
    weightedGram hR.eigenvalues (eigenMatrix R hR) = M := by
  dsimp
  let R := realRepresentative M
  let hR := realRepresentative_symmetric M hM hpres
  let U : Matrix Idx Idx ℝ := hR.eigenvectorUnitary
  have hs : R = U * Matrix.diagonal hR.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hR.spectral_theorem
  have hc := congrArg (fun A : Matrix Idx Idx ℝ => A.map Complex.ofReal) hs
  rw [real_cast_mul, real_cast_mul, real_cast_diagonal, real_cast_star] at hc
  rw [weightedGram_eigenFrame]
  conv_rhs =>
    rw [realRepresentative_inverse M hpres, hc]
  simp only [eigenFrame, U, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end
end AME113Results.QutritGramSpectralReconstruction
