import AME113Results.ParentCartanDephasing

/-! Exact Choi block loss in the Cartan basis, with the physical factor81. -/

namespace AME113Results.ChoiDephasingLoss

open QutritHermitianCoordinates QutritHermitianSpectral QutritGramDirichlet QutritDephasingGap
open ComplementaryChoiGram ChoiSchwarz Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι]

theorem rank_one_gram_form (x v : Idx → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ v) = (‖star x ⬝ᵥ v‖^2 : ℝ) := by
  have hm : Matrix.vecMulVec x (star x) *ᵥ v = (star x ⬝ᵥ v) • x := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
      Pi.smul_apply, smul_eq_mul, sum_mul]
    apply sum_congr rfl
    intro q _
    ring
  rw [hm,dotProduct_smul]
  have hc : star (star x ⬝ᵥ v) = star v ⬝ᵥ x := by
    simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
  rw [← hc]
  change (star x ⬝ᵥ v)*(starRingEnd ℂ) (star x ⬝ᵥ v) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem weightedGram_form (w : ι → ℝ) (X : ι → QMat) (F : QMat) :
    star (matrixVector F) ⬝ᵥ (weightedGram w X *ᵥ matrixVector F) =
      ∑ k, (w k : ℂ)*(‖Matrix.trace ((X k)ᴴ*F)‖^2 : ℝ) := by
  have hg : weightedGram w X = ∑ k, (w k : ℂ) •
      Matrix.vecMulVec (matrixVector (X k)) (star (matrixVector (X k))) := by
    ext p q
    simp only [weightedGram, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      matrixVector, Pi.star_apply, smul_eq_mul]
    apply sum_congr rfl
    intro k _
    ring
  rw [hg,Matrix.sum_mulVec,dotProduct_sum]
  simp only [Matrix.smul_mulVec,dotProduct_smul,rank_one_gram_form,smul_eq_mul,
    ← trace_adjoint_pair]

def rotatedUnit (U : Matrix.unitaryGroup (Fin 3) ℂ) (a b : Fin 3) : QMat :=
  (U : QMat)*Matrix.single a b 1*(U : QMat)ᴴ

theorem trace_rotatedUnit (U : Matrix.unitaryGroup (Fin 3) ℂ) (X : QMat) (a b : Fin 3) :
    Matrix.trace (X*rotatedUnit U a b) = ((U : QMat)ᴴ*X*(U : QMat)) b a := by
  calc
    _ = Matrix.trace ((X*(U : QMat)*Matrix.single a b 1)*(U : QMat)ᴴ) := by
      simp only [rotatedUnit,Matrix.mul_assoc]
    _ = Matrix.trace ((U : QMat)ᴴ*(X*(U : QMat)*Matrix.single a b 1)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (((U : QMat)ᴴ*X*(U : QMat))*Matrix.single a b 1) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [Matrix.trace_mul_single]

variable {J : Type*} [Fintype J]

/-- One transformed input block of the actual unnormalized Choi matrix. -/
def basisBlock (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (a b : Fin 3) : Matrix J J ℂ :=
  choiAction A (rotatedUnit U a b)

/-- Squared Frobenius loss of the parent `243 A` under this local dephasing. -/
def basisBlockLoss (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) : ℝ :=
  59049 * ∑ a, ∑ b, if a = b then 0 else
    (Matrix.trace ((basisBlock A U a b)ᴴ*basisBlock A U a b)).re

theorem basisBlock_gram (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ) (hA : A.IsHermitian)
    (w : ι → ℝ) (X : ι → QMat) (hX : ∀ k, (X k).IsHermitian)
    (hg : (729 : ℂ) • gramMatrix A = weightedGram w X)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (a b : Fin 3) :
    729*(Matrix.trace ((basisBlock A U a b)ᴴ*basisBlock A U a b)).re =
      ∑ k, w k*‖((U : QMat)ᴴ*X k*(U : QMat)) b a‖^2 := by
  have hc : (729 : ℂ)*Matrix.trace ((basisBlock A U a b)ᴴ*basisBlock A U a b) =
      ∑ k, (w k : ℂ)*(‖((U : QMat)ᴴ*X k*(U : QMat)) b a‖^2 : ℝ) := by
    rw [basisBlock,action_trace_eq_gram_form A hA.eq]
    change (729 : ℂ)*(star (matrixVector (rotatedUnit U a b)) ⬝ᵥ
      (gramMatrix A *ᵥ matrixVector (rotatedUnit U a b))) = _
    rw [← smul_eq_mul,← dotProduct_smul,← Matrix.smul_mulVec,hg,weightedGram_form]
    apply sum_congr rfl
    intro k _
    rw [(hX k).eq,trace_rotatedUnit]
  have hr := congrArg Complex.re hc
  simpa [pow_two,Complex.mul_re,Complex.mul_im] using hr

/-- The local Choi loss equals 81 times the weighted off-diagonal Gram loss. -/
theorem basisBlockLoss_eq (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ) (hA : A.IsHermitian)
    (w : ι → ℝ) (X : ι → QMat) (hX : ∀ k, (X k).IsHermitian)
    (hg : (729 : ℂ) • gramMatrix A = weightedGram w X)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    basisBlockLoss A U = 81*∑ k, w k*offDiagonalEnergy U (X k) := by
  have he : (729 : ℝ)*(∑ a, ∑ b, if a = b then 0 else
      (Matrix.trace ((basisBlock A U a b)ᴴ*basisBlock A U a b)).re) =
      ∑ a, ∑ b, ∑ k, w k*(if a = b then 0 else ‖((U : QMat)ᴴ*X k*(U : QMat)) b a‖^2) := by
    simp only [mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab]
      exact basisBlock_gram A hA w X hX hg U a b
  have hr : (∑ a, ∑ b, ∑ k, w k*(if a = b then 0 else
      ‖((U : QMat)ᴴ*X k*(U : QMat)) b a‖^2)) = ∑ k, w k*offDiagonalEnergy U (X k) := by
    conv_lhs =>
      arg 2
      intro a
      rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp only [offDiagonalEnergy,mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    simp only [eq_comm]
  rw [hr] at he
  unfold basisBlockLoss
  linarith

end
end AME113Results.ChoiDephasingLoss
