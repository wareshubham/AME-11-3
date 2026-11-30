import AME113Results.QutritGramSpectralReconstruction

/-! The weighted commutator identity on the actual physical Gram eigenmatrices. -/

namespace AME113Results.ParentGramDirichlet

open QutritHermitianCoordinates QutritGramCenter QutritCartanPlane QutritHermitianSpectral
open QutritGramDirichlet QutritGramSpectralReconstruction ParentGramTensor ParentCommutatorGram
open OpenQuantumProblem35 SixSiteCuts Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι]

def augmentWeight (w : ι → ℝ) : Option ι → ℝ
  | none => 1/3
  | some i => w i

def augmentMatrix (X : ι → QMat) : Option ι → QMat
  | none => 1
  | some i => X i

theorem weightedGram_augment (w : ι → ℝ) (X : ι → QMat) :
    weightedGram (augmentWeight w) (augmentMatrix X) = identityProjection+weightedGram w X := by
  ext p q
  simp only [weightedGram, Fintype.sum_option, augmentWeight, augmentMatrix,
    identityProjection, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    identityVector, matrixVector, Pi.star_apply, smul_eq_mul]
  norm_num
  ring

@[simp] theorem commutatorEnergy_one_left (X : QMat) : commutatorEnergy 1 X = 0 := by
  simp [commutatorEnergy, QutritGramDirichlet.commutator]

@[simp] theorem commutatorEnergy_one_right (X : QMat) : commutatorEnergy X 1 = 0 := by
  simp [commutatorEnergy, QutritGramDirichlet.commutator]

theorem energy_augment (w : ι → ℝ) (X : ι → QMat) :
    (∑ k, ∑ l, augmentWeight w k*augmentWeight w l*
      commutatorEnergy (augmentMatrix X k) (augmentMatrix X l)) =
      ∑ k, ∑ l, w k*w l*commutatorEnergy (X k) (X l) := by
  simp [Fintype.sum_option, augmentWeight, augmentMatrix]

def parentEigenvalue {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : Idx → ℝ :=
  (realCenteredParentGram_positive hψ B i hi).isHermitian.eigenvalues

def parentEigenmatrix {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : Idx → QMat :=
  eigenMatrix (realCenteredParentGram ψ B i hi) (realCenteredParentGram_positive hψ B i hi).isHermitian

theorem parentEigenmatrix_hermitian {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (j : Idx) :
    (parentEigenmatrix hψ B i hi j).IsHermitian := realMatrix_hermitian _

theorem parentEigenvalue_nonneg {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (j : Idx) :
    0 ≤ parentEigenvalue hψ B i hi j := (realCenteredParentGram_positive hψ B i hi).eigenvalues_nonneg j

theorem parentEigenmatrix_reconstruct {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    weightedGram (parentEigenvalue hψ B i hi) (parentEigenmatrix hψ B i hi) =
      centeredParentGram ψ B i hi :=
  weightedGram_reconstruct _ (centeredParentGram_positive hψ B i hi).isHermitian
    (centeredParentGram_preserves ψ B i hi)

/-- Exact physical weighted Dirichlet energy, with the same deficit as the parent commutator. -/
theorem parent_weighted_commutator_identity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (∑ k, ∑ l, parentEigenvalue hψ B i hi k*parentEigenvalue hψ B i hi l*
      commutatorEnergy (parentEigenmatrix hψ B i hi k) (parentEigenmatrix hψ B i hi l)) =
      2*gramDeficit ψ B i hi := by
  let w := parentEigenvalue hψ B i hi
  let X := parentEigenmatrix hψ B i hi
  have hg : weightedGram (augmentWeight w) (augmentMatrix X) = parentGram ψ B i hi := by
    rw [weightedGram_augment, parentEigenmatrix_reconstruct hψ B i hi]
    unfold centeredParentGram
    abel
  have hh (j : Option Idx) : (augmentMatrix X j).IsHermitian := by
    cases j with
    | none => exact Matrix.isHermitian_one
    | some j => exact parentEigenmatrix_hermitian hψ B i hi j
  have hc (a b : Fin 3) :
      ∑ c, weightedGram (augmentWeight w) (augmentMatrix X) (a,c) (b,c) = (1 : QMat) a b := by
    rw [hg]
    exact parentGram_square_contraction hψ B i hi a b
  have hs (a b c d : Fin 3) :
      weightedGram (augmentWeight w) (augmentMatrix X) (a,b) (c,d) =
      weightedGram (augmentWeight w) (augmentMatrix X) (a,c) (b,d) := by
    rw [hg]
    exact parentGram_inner_swap hψ B i hi a b c d
  have he := weighted_commutator_identity (augmentWeight w) (augmentMatrix X) hh hc hs
  rw [energy_augment, hg] at he
  exact he

end
end AME113Results.ParentGramDirichlet
