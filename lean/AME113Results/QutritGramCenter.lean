import AME113Results.ParentGramTensor

/-! Removing the actual identity eigenvector gives the positive trace-two Gram. -/

namespace AME113Results.QutritGramCenter

open QutritHermitianCoordinates ParentGramTensor ParentCommutatorGram Finset
open OpenQuantumProblem35 SixSiteCuts
open scoped BigOperators Matrix ComplexOrder

noncomputable section

/-- Orthogonal projection onto the identity matrix in Hilbert--Schmidt space. -/
def identityProjection : SuperMat :=
  (1/3 : ℂ) • Matrix.vecMulVec identityVector (star identityVector)

theorem identityVector_star : star identityVector = identityVector := by
  ext p
  simp [identityVector, matrixVector, Matrix.one_apply]

theorem identityVector_square : star identityVector ⬝ᵥ identityVector = 3 := by
  simp [identityVector, matrixVector, dotProduct, Matrix.one_apply, Fintype.sum_prod_type]

theorem identityProjection_hermitian : identityProjection.IsHermitian := by
  ext p q
  simp only [identityProjection, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_mul, star_star]
  norm_num
  ring

theorem identityProjection_idempotent : identityProjection*identityProjection = identityProjection := by
  rw [identityProjection, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.vecMulVec_mul_vecMulVec, identityVector_square, Matrix.vecMulVec_smul, smul_smul]
  norm_num

theorem identityProjection_trace : Matrix.trace identityProjection = 1 := by
  simp [identityProjection, Matrix.trace, Matrix.diag, identityVector, matrixVector,
    Matrix.vecMulVec_apply, Matrix.one_apply, Fintype.sum_prod_type]

theorem identityProjection_posSemidef : identityProjection.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self identityProjection
  rwa [identityProjection_hermitian.eq, identityProjection_idempotent] at h

theorem mul_identityProjection (M : SuperMat) (hM : M *ᵥ identityVector = identityVector) :
    M*identityProjection = identityProjection := by
  rw [identityProjection, Matrix.mul_smul, Matrix.mul_vecMulVec, hM]

theorem identityProjection_mul (M : SuperMat) (hherm : M.IsHermitian)
    (hM : M *ᵥ identityVector = identityVector) : identityProjection*M = identityProjection := by
  have h := congrArg Matrix.conjTranspose (mul_identityProjection M hM)
  simpa only [Matrix.conjTranspose_mul, hherm.eq, identityProjection_hermitian.eq] using h

/-- The centering is the actual compression to the orthogonal complement of identity. -/
theorem centered_eq_compression (M : SuperMat) (hherm : M.IsHermitian)
    (hM : M *ᵥ identityVector = identityVector) :
    M-identityProjection = (1-identityProjection)ᴴ * M * (1-identityProjection) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, identityProjection_hermitian.eq,
    Matrix.sub_mul, Matrix.one_mul, identityProjection_mul M hherm hM,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_identityProjection M hM,
    identityProjection_idempotent]
  abel

theorem centered_posSemidef (M : SuperMat) (hM : M.PosSemidef)
    (hfixed : M *ᵥ identityVector = identityVector) : (M-identityProjection).PosSemidef := by
  rw [centered_eq_compression M hM.isHermitian hfixed]
  exact hM.conjTranspose_mul_mul_same _

theorem centered_contraction (M : SuperMat) (hM : (1-M).PosSemidef) :
    (1-(M-identityProjection)).PosSemidef := by
  have he : 1-(M-identityProjection) = (1-M)+identityProjection := by abel
  rw [he]
  exact hM.add identityProjection_posSemidef

theorem centered_square_trace (M : SuperMat) (hherm : M.IsHermitian)
    (hM : M *ᵥ identityVector = identityVector) :
    Matrix.trace ((M-identityProjection)*(M-identityProjection)) = Matrix.trace (M*M)-1 := by
  have hp : (M-identityProjection)*(M-identityProjection) = M*M-identityProjection := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, mul_identityProjection M hM,
      identityProjection_mul M hherm hM, identityProjection_idempotent]
    abel
  rw [hp, Matrix.trace_sub, identityProjection_trace]

/-- The identity projection is trace times the identity, with its exact normalization. -/
theorem identityProjection_action (X : QMat) :
    coordinateMatrix (identityProjection *ᵥ matrixVector X) =
      (Matrix.trace X / 3) • (1 : QMat) := by
  ext a b
  by_cases hab : a = b <;>
    simp [coordinateMatrix, identityProjection, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec, identityVector, matrixVector, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.trace, hab]
  ring

theorem identityProjection_preservesHermitian : PreservesHermitian identityProjection := by
  intro X hX
  rw [identityProjection_action]
  apply Matrix.isHermitian_one.smul
  change star (Matrix.trace X / 3) = Matrix.trace X / 3
  rw [star_div₀, ← Matrix.trace_conjTranspose, hX.eq]
  norm_num

theorem centered_preservesHermitian (M : SuperMat) (hM : PreservesHermitian M) :
    PreservesHermitian (M-identityProjection) :=
  preservesHermitian_sub M identityProjection hM identityProjection_preservesHermitian

/-- Concrete trace-two positive contraction for the physical shared-qutrit cut. -/
def centeredParentGram (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : SuperMat :=
  parentGram ψ B i hi - identityProjection

theorem centeredParentGram_positive {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : (centeredParentGram ψ B i hi).PosSemidef :=
  centered_posSemidef _ (parentGram_posSemidef ψ B i hi) (parentGram_fixes_identity hψ B i hi)

theorem centeredParentGram_contraction {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : (1-centeredParentGram ψ B i hi).PosSemidef :=
  centered_contraction _ (parentGram_contraction hψ B i hi)

theorem centeredParentGram_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : Matrix.trace (centeredParentGram ψ B i hi) = 2 := by
  rw [centeredParentGram, Matrix.trace_sub, parentGram_trace hψ, identityProjection_trace]
  norm_num

theorem centeredParentGram_deficit {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    2-(Matrix.trace (centeredParentGram ψ B i hi * centeredParentGram ψ B i hi)).re =
      gramDeficit ψ B i hi := by
  rw [centeredParentGram, centered_square_trace _ (parentGram_posSemidef ψ B i hi).isHermitian
    (parentGram_fixes_identity hψ B i hi)]
  simp only [Complex.sub_re, Complex.one_re, gramDeficit]
  ring

/-- The real symmetric Gram used by the actual Hermitian spectral construction. -/
def realCenteredParentGram (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    Matrix Idx Idx ℝ := realRepresentative (centeredParentGram ψ B i hi)

theorem centeredParentGram_preserves (ψ : StateVector 11 3)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : PreservesHermitian (centeredParentGram ψ B i hi) :=
  centered_preservesHermitian _ (parentGram_preservesHermitian ψ B i hi)

theorem realCenteredParentGram_positive {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : (realCenteredParentGram ψ B i hi).PosSemidef :=
  realRepresentative_posSemidef _ (centeredParentGram_positive hψ B i hi)
    (centeredParentGram_preserves ψ B i hi)

theorem realCenteredParentGram_contraction {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : (1-realCenteredParentGram ψ B i hi).PosSemidef :=
  realRepresentative_contraction _ (centeredParentGram_contraction hψ B i hi)
    (centeredParentGram_preserves ψ B i hi)

theorem realCenteredParentGram_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : Matrix.trace (realCenteredParentGram ψ B i hi) = 2 := by
  rw [realCenteredParentGram, realRepresentative_trace, centeredParentGram_trace hψ]
  norm_num

theorem realCenteredParentGram_deficit {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    2-Matrix.trace (realCenteredParentGram ψ B i hi * realCenteredParentGram ψ B i hi) =
      gramDeficit ψ B i hi := by
  rw [realCenteredParentGram, realRepresentative_square_trace _
    (centeredParentGram_preserves ψ B i hi)]
  exact centeredParentGram_deficit hψ B i hi

end
end AME113Results.QutritGramCenter
