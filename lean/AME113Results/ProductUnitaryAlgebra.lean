import AME113Results.ProductBases
import AME113Results.WeylSpectrum

/-! Actual tensor-unitary algebra and state-error bounds for local commutators. -/

namespace AME113Results.ProductUnitaryAlgebra

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem productMatrix_mul (U V : Fin n → QutritMatrix) :
    productMatrix U*productMatrix V = productMatrix (fun i => U i*V i) := by
  ext x y
  simp only [Matrix.mul_apply,productMatrix,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i => fun z : Fin 3 => U i (x i) z*V i z (y i))).symm

theorem productMatrix_adjoint (U : Fin n → QutritMatrix) :
    (productMatrix U)ᴴ = productMatrix (fun i => (U i)ᴴ) := by
  ext x y
  simp [productMatrix,Matrix.conjTranspose_apply]

theorem productMatrix_identity : productMatrix (fun _ : Fin n => (1 : QutritMatrix)) = 1 := by
  ext x y
  simp only [productMatrix,Matrix.one_apply]
  exact productIndicator x y

def tensorUnitary (U : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix.unitaryGroup (Config n 3) ℂ :=
  ⟨productMatrix (fun i => (U i : QutritMatrix)),Matrix.mem_unitaryGroup_iff'.mpr
    (productMatrix_col_unitary _ (fun i => ⟨Unitary.coe_mul_star_self (U i),Unitary.coe_star_mul_self (U i)⟩))⟩

theorem tensorUnitary_mul (U V : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) :
    tensorUnitary U*tensorUnitary V = tensorUnitary (fun i => U i*V i) := by
  apply Subtype.ext
  exact productMatrix_mul _ _

theorem tensorUnitary_star (U : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) :
    star (tensorUnitary U) = tensorUnitary (fun i => star (U i)) := by
  apply Subtype.ext
  exact productMatrix_adjoint _

theorem matrixAct_sub (A : Matrix (Config n 3) (Config n 3) ℂ) (u v : StateVector n 3) :
    matrixAct A (u-v) = matrixAct A u-matrixAct A v := by
  apply PiLp.ext
  exact congrFun (Matrix.mulVec_sub A (u : Config n 3 → ℂ) v)

def stateError (U : Matrix.unitaryGroup (Config n 3) ℂ) (ψ : StateVector n 3) : ℝ :=
  ‖matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ) ψ-ψ‖

/-- The vector error of a product of two actual unitaries is subadditive. -/
theorem stateError_mul (U V : Matrix.unitaryGroup (Config n 3) ℂ) (ψ : StateVector n 3) :
    stateError (U*V) ψ ≤ stateError U ψ+stateError V ψ := by
  have hU : (U : Matrix (Config n 3) (Config n 3) ℂ)ᴴ*(U : Matrix (Config n 3) (Config n 3) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have he : matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ)
      (matrixAct (V : Matrix (Config n 3) (Config n 3) ℂ) ψ-ψ)+
      (matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ) ψ-ψ) =
      matrixAct ((U*V : Matrix.unitaryGroup (Config n 3) ℂ) : Matrix (Config n 3) (Config n 3) ℂ) ψ-ψ := by
    rw [matrixAct_sub,matrixAct_mul]
    change _ = matrixAct ((U : Matrix (Config n 3) (Config n 3) ℂ)*
      (V : Matrix (Config n 3) (Config n 3) ℂ)) ψ-ψ
    abel
  have hn := norm_add_le
    (matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ)
      (matrixAct (V : Matrix (Config n 3) (Config n 3) ℂ) ψ-ψ))
    (matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ) ψ-ψ)
  rw [he,matrixAct_norm_of_unitary _ hU] at hn
  simpa only [stateError,add_comm] using hn

/-- Inversion preserves the state error exactly. -/
theorem stateError_star (U : Matrix.unitaryGroup (Config n 3) ℂ) (ψ : StateVector n 3) :
    stateError (star U) ψ = stateError U ψ := by
  have hU : (U : Matrix (Config n 3) (Config n 3) ℂ)ᴴ*(U : Matrix (Config n 3) (Config n 3) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hUU : (U : Matrix (Config n 3) (Config n 3) ℂ)*(U : Matrix (Config n 3) (Config n 3) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  unfold stateError
  rw [← matrixAct_norm_of_unitary _ hU,matrixAct_sub,matrixAct_mul]
  change ‖matrixAct ((U : Matrix (Config n 3) (Config n 3) ℂ)*
      (U : Matrix (Config n 3) (Config n 3) ℂ)ᴴ) ψ-
      matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ) ψ‖ = _
  rw [hUU,matrixAct_one,norm_sub_rev]

/-- Changing the state basis conjugates the actual observable without changing
its vector error. -/
theorem stateError_conjugate (U V : Matrix.unitaryGroup (Config n 3) ℂ)
    (ψ : StateVector n 3) :
    stateError (star U*V*U) ψ =
      stateError V (matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ) ψ) := by
  have hU : (U : Matrix (Config n 3) (Config n 3) ℂ)ᴴ*(U : Matrix (Config n 3) (Config n 3) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hUs : ((star U : Matrix.unitaryGroup (Config n 3) ℂ) : Matrix (Config n 3) (Config n 3) ℂ)ᴴ*
      ((star U : Matrix.unitaryGroup (Config n 3) ℂ) : Matrix (Config n 3) (Config n 3) ℂ) = 1 :=
    Unitary.coe_star_mul_self (star U)
  have he : matrixAct ((star U : Matrix.unitaryGroup (Config n 3) ℂ) : Matrix (Config n 3) (Config n 3) ℂ)
      (matrixAct (V : Matrix (Config n 3) (Config n 3) ℂ)
        (matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ) ψ)-
          matrixAct (U : Matrix (Config n 3) (Config n 3) ℂ) ψ) =
      matrixAct ((star U*V*U : Matrix.unitaryGroup (Config n 3) ℂ) : Matrix (Config n 3) (Config n 3) ℂ) ψ-ψ := by
    rw [matrixAct_sub,matrixAct_mul,matrixAct_mul,matrixAct_mul]
    change matrixAct (((U : Matrix (Config n 3) (Config n 3) ℂ)ᴴ*
      (V : Matrix (Config n 3) (Config n 3) ℂ))*(U : Matrix (Config n 3) (Config n 3) ℂ)) ψ-
      matrixAct ((U : Matrix (Config n 3) (Config n 3) ℂ)ᴴ*(U : Matrix (Config n 3) (Config n 3) ℂ)) ψ = _
    rw [hU,matrixAct_one]
    rfl
  unfold stateError
  rw [← he,matrixAct_norm_of_unitary _ hUs]

def unitaryCommutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup ι ℂ := U*V*star U*star V

/-- The physical unitary commutator error is at most twice the sum of the
two original vector errors. -/
theorem stateError_commutator (U V : Matrix.unitaryGroup (Config n 3) ℂ)
    (ψ : StateVector n 3) :
    stateError (unitaryCommutator U V) ψ ≤ 2*(stateError U ψ+stateError V ψ) := by
  have h₁ := stateError_mul U V ψ
  have h₂ := stateError_mul (U*V) (star U) ψ
  have h₃ := stateError_mul (U*V*star U) (star V) ψ
  rw [stateError_star] at h₂ h₃
  unfold unitaryCommutator
  linarith

theorem tensorUnitary_commutator (U V : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) :
    unitaryCommutator (tensorUnitary U) (tensorUnitary V) =
      tensorUnitary (fun i => unitaryCommutator (U i) (V i)) := by
  simp only [unitaryCommutator,tensorUnitary_star,tensorUnitary_mul]

end
end AME113Results.ProductUnitaryAlgebra
