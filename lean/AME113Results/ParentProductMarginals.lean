import AME113Results.ParentPartialTrace
import AME113Results.ProductBases
import AME113Results.WeylSpectrum

/-! Arbitrary physical partial traces under a product change of basis. -/

namespace AME113Results.ParentProductMarginals

open OpenQuantumProblem35 Finset AS
open scoped BigOperators Matrix

noncomputable section

variable {n : ℕ}

def subProductMatrix (S : Finset (Fin n)) (U : Fin n → QutritMatrix) :
    Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ := fun a b => ∏ i : S, U i (a i) (b i)

theorem subProductMatrix_col_unitary (S : Finset (Fin n)) (U : Fin n → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) :
    (subProductMatrix S U)ᴴ * subProductMatrix S U = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, subProductMatrix, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : S => fun z : Fin 3 => star (U i z (x i)) * U i z (y i))]
  have ho (i : S) : (∑ z : Fin 3, star (U i z (x i)) * U i z (y i)) =
      if x i = y i then 1 else 0 := by
    have h := congrFun (congrFun (hU i).2 (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [ho]
  rw [Matrix.one_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    rw [if_neg hxy]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem subProductMatrix_row_unitary (S : Finset (Fin n)) (U : Fin n → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) :
    subProductMatrix S U * (subProductMatrix S U)ᴴ = 1 := by
  have h := subProductMatrix_col_unitary S U hU
  exact mul_eq_one_comm.mp h

theorem productMatrix_split (S : Finset (Fin n)) (U : Fin n → QutritMatrix)
    (a b : ConfigOn S 3) (z w : ConfigOn Sᶜ 3) :
    productMatrix U (splice S a z) (splice S b w) =
      subProductMatrix S U a b * subProductMatrix Sᶜ U z w := by
  classical
  unfold productMatrix
  rw [← prod_mul_prod_compl S, ← prod_coe_sort S, ← prod_coe_sort Sᶜ]
  simp only [splice_mem, splice_compl, subProductMatrix]

def subsetCut (ψ : StateVector n 3) (S : Finset (Fin n)) :
    Matrix (ConfigOn S 3) (ConfigOn Sᶜ 3) ℂ := fun a z => ψ (splice S a z)

theorem subsetCut_transformed (ψ : StateVector n 3) (S : Finset (Fin n))
    (U : Fin n → QutritMatrix) :
    subsetCut (productBasisTransform U ψ) S =
      subProductMatrix S U * subsetCut ψ S * (subProductMatrix Sᶜ U)ᵀ := by
  classical
  ext a z
  change (∑ y, productMatrix U (splice S a z) y * ψ y) = _
  rw [sum_split S]
  simp_rw [productMatrix_split]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, subsetCut]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  ring

theorem reduced_eq_subsetCut (ψ : StateVector n 3) (S : Finset (Fin n)) :
    reduced S ψ = subsetCut ψ S * (subsetCut ψ S)ᴴ := rfl

theorem reduced_local_unitary (ψ : StateVector n 3) (S : Finset (Fin n))
    (U : Fin n → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i)) :
    reduced S (productBasisTransform U ψ) =
      subProductMatrix S U * reduced S ψ * (subProductMatrix S U)ᴴ := by
  let A := subProductMatrix S U
  let B := subProductMatrix Sᶜ U
  let C := subsetCut ψ S
  have hB : Bᵀ * (Bᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose (subProductMatrix_col_unitary Sᶜ U hU)
    simpa only [Matrix.transpose_mul, Matrix.conjTranspose_transpose,
      Matrix.transpose_conjTranspose, Matrix.transpose_one] using h
  rw [reduced_eq_subsetCut, subsetCut_transformed, reduced_eq_subsetCut]
  change (A*C*Bᵀ)*(A*C*Bᵀ)ᴴ = A*(C*Cᴴ)*Aᴴ
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = A*(C*(Bᵀ*(Bᵀ)ᴴ)*Cᴴ)*Aᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.mul_one]

theorem purity_local_unitary (ψ : StateVector n 3) (S : Finset (Fin n))
    (U : Fin n → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i)) :
    purity S (productBasisTransform U ψ) = purity S ψ := by
  apply Complex.ofReal_injective
  rw [purity_eq_trace, purity_eq_trace, reduced_local_unitary ψ S U hU]
  let A := subProductMatrix S U
  let R := reduced S ψ
  have hA : Aᴴ*A = 1 := subProductMatrix_col_unitary S U hU
  change Matrix.trace ((A*R*Aᴴ)*(A*R*Aᴴ)) = Matrix.trace (R*R)
  have hprod : (A*R*Aᴴ)*(A*R*Aᴴ) = A*(R*R)*Aᴴ := by
    calc
      _ = A*R*(Aᴴ*A)*R*Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul]

theorem norm_productBasisTransform (ψ : StateVector n 3) (U : Fin n → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) : ‖productBasisTransform U ψ‖ = ‖ψ‖ :=
  matrixAct_norm_of_unitary (productMatrix U) (productMatrix_col_unitary U hU) ψ

end

end AME113Results.ParentProductMarginals
