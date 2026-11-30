import AME113Results.CoordinateDephasing
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The Cartan Choi loss is the actual physical loss in a product basis. -/

namespace AME113Results.TensorChoiDephasing

open ChoiDephasingLoss ChoiSchwarz ComplementaryChoiGram CoordinateDephasing
open QutritHermitianCoordinates Finset
open scoped BigOperators Matrix Kronecker ComplexOrder

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem rotatedUnit_apply (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (a b c d : Fin 3) : rotatedUnit U a b c d = (U : QMat) c a*star ((U : QMat) d b) := by
  simp [rotatedUnit,Matrix.mul_apply,Matrix.single,Matrix.conjTranspose_apply,ite_and]

omit [DecidableEq J] in
/-- The physical input change of basis is the transpose of the Cartan unitary;
the remaining tensor factors conjugate each Choi block unitarily. -/
theorem tensor_conjugate_block (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (V : Matrix J J ℂ) (a b : Fin 3) :
    block (((U : QMat)ᵀ ⊗ₖ V)*A*((U : QMat)ᵀ ⊗ₖ V)ᴴ) a b =
      V*basisBlock A U a b*Vᴴ := by
  ext j l
  simp only [block,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.transpose_apply,Fintype.sum_prod_type,star_mul,basisBlock,choiAction,rotatedUnit_apply]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  let e : (Fin 3 × J × Fin 3 × J) ≃ (J × J × Fin 3 × Fin 3) := {
    toFun p := (p.2.1,p.2.2.2,p.2.2.1,p.1)
    invFun p := (p.2.2.2,p.1,p.2.2.1,p.2.1)
    left_inv _ := rfl
    right_inv _ := rfl }
  have he := Fintype.sum_equiv e
    (fun p : Fin 3 × J × Fin 3 × J =>
      (U : QMat) p.2.2.1 a*V j p.2.2.2*A (p.2.2.1,p.2.2.2) (p.1,p.2.1)*
        (star (V l p.2.1)*star ((U : QMat) p.1 b)))
    (fun p : J × J × Fin 3 × Fin 3 =>
      V j p.2.1*((U : QMat) p.2.2.1 a*star ((U : QMat) p.2.2.2 b)*
        A (p.2.2.1,p.2.1) (p.2.2.2,p.1))*star (V l p.1))
    (by intro p; dsimp [e]; ring)
  simpa only [Fintype.sum_prod_type] using he

theorem trace_frobenius_unitary (V : Matrix.unitaryGroup J ℂ) (X : Matrix J J ℂ) :
    Matrix.trace (((V : Matrix J J ℂ)*X*(V : Matrix J J ℂ)ᴴ)ᴴ*
      ((V : Matrix J J ℂ)*X*(V : Matrix J J ℂ)ᴴ)) = Matrix.trace (Xᴴ*X) := by
  have hV : (V : Matrix J J ℂ)ᴴ*(V : Matrix J J ℂ) = 1 := Unitary.coe_star_mul_self V
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have he : (V : Matrix J J ℂ)*Xᴴ*(V : Matrix J J ℂ)ᴴ*
      ((V : Matrix J J ℂ)*X*(V : Matrix J J ℂ)ᴴ) =
      (V : Matrix J J ℂ)*(Xᴴ*X)*(V : Matrix J J ℂ)ᴴ := by
    calc
      _ = (V : Matrix J J ℂ)*Xᴴ*((V : Matrix J J ℂ)ᴴ*(V : Matrix J J ℂ))*X*(V : Matrix J J ℂ)ᴴ := by noncomm_ring
      _ = _ := by rw [hV,Matrix.mul_one]; noncomm_ring
  rw [← Matrix.mul_assoc (V : Matrix J J ℂ) Xᴴ (V : Matrix J J ℂ)ᴴ,
    he,Matrix.trace_mul_comm,← Matrix.mul_assoc,hV,Matrix.one_mul]

/-- A product basis change on the other sites leaves the local dephasing
loss unchanged, with the exact parent normalization 243². -/
theorem transformed_input_loss (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (V : Matrix.unitaryGroup J ℂ) :
    59049*(∑ a, ∑ b, if a = b then (0 : ℝ) else
      (Matrix.trace ((block (((U : QMat)ᵀ ⊗ₖ (V : Matrix J J ℂ))*A*
        ((U : QMat)ᵀ ⊗ₖ (V : Matrix J J ℂ))ᴴ) a b)ᴴ*
        block (((U : QMat)ᵀ ⊗ₖ (V : Matrix J J ℂ))*A*
          ((U : QMat)ᵀ ⊗ₖ (V : Matrix J J ℂ))ᴴ) a b)).re) = basisBlockLoss A U := by
  simp_rw [tensor_conjugate_block,trace_frobenius_unitary]
  rfl

end
end AME113Results.TensorChoiDephasing
