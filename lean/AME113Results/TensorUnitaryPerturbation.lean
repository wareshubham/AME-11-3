import AME113Results.ProductUnitaryAlgebra
import AME113Results.ParentLocalTwirl
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Operator-norm perturbation bounds for actual tensor products of local unitaries. -/
namespace AME113Results.TensorUnitaryPerturbation

open OpenQuantumProblem35 ProductUnitaryAlgebra ParentWeylTrials Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Config n 3) (Config n 3) ℂ

theorem localMatrix_eq_product (i : Fin n) (A : QutritMatrix) :
    localMatrix i A = productMatrix (fun j => if j = i then A else 1) := by
  classical
  ext x y
  rw [productMatrix,← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true]
  have he (j : Fin n) (hj : j ∈ univ.erase i) :
      (if j = i then A else 1) (x j) (y j) = if x j = y j then (1 : ℂ) else 0 := by
    rw [if_neg (mem_erase.mp hj).1]
    rfl
  rw [prod_congr rfl he]
  unfold localMatrix
  by_cases hxy : ∀ j, j ≠ i → x j = y j
  · rw [if_pos hxy]
    have hp : ∏ j ∈ univ.erase i, (if x j = y j then (1 : ℂ) else 0) = 1 := by
      apply prod_eq_one
      intro j hj
      exact if_pos (hxy j (mem_erase.mp hj).1)
    rw [hp,mul_one]
  · rw [if_neg hxy]
    push Not at hxy
    obtain ⟨j,hji,hj⟩ := hxy
    have hp : ∏ j ∈ univ.erase i, (if x j = y j then (1 : ℂ) else 0) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ j⟩) (if_neg hj)
    rw [hp,mul_zero]

theorem localMatrix_one (i : Fin n) : localMatrix i (1 : QutritMatrix) = 1 := by
  rw [localMatrix_eq_product]
  simpa using (productMatrix_identity (n := n))

theorem localMatrix_mul (i : Fin n) (A B : QutritMatrix) :
    localMatrix i (A*B) = localMatrix i A*localMatrix i B := by
  simp only [localMatrix_eq_product,productMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem localMatrix_add (i : Fin n) (A B : QutritMatrix) :
    localMatrix i (A+B) = localMatrix i A+localMatrix i B := by
  ext x y
  simp only [localMatrix,Matrix.add_apply]
  split_ifs <;> simp

theorem localMatrix_smul (i : Fin n) (c : ℂ) (A : QutritMatrix) :
    localMatrix i (c • A) = c • localMatrix i A := by
  ext x y
  simp only [localMatrix,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> simp

def localEmbedding (i : Fin n) : QutritMatrix →⋆ₐ[ℂ] Mat n where
  toFun := localMatrix i
  map_zero' := by ext x y; simp [localMatrix]
  map_one' := localMatrix_one i
  map_add' := localMatrix_add i
  map_mul' := localMatrix_mul i
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,localMatrix_smul,localMatrix_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' A := (localMatrix_conjTranspose i A).symm

theorem localEmbedding_injective (i : Fin n) : Function.Injective (localEmbedding i) := by
  classical
  intro A B h
  ext a b
  let x : Config n 3 := Function.update (fun _ => 0) i a
  let y : Config n 3 := Function.update (fun _ => 0) i b
  have hxy : ∀ j, j ≠ i → x j = y j := by
    intro j hj
    simp [x,y,Function.update_of_ne hj]
  have he := congrArg (fun M : Mat n => M x y) h
  change (if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0) =
    (if ∀ j, j ≠ i → x j = y j then B (x i) (y i) else 0) at he
  rw [if_pos hxy,if_pos hxy] at he
  simpa only [x,y,Function.update_self] using he

theorem localMatrix_norm (i : Fin n) (A : QutritMatrix) : ‖localMatrix i A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (localEmbedding i) (localEmbedding_injective i) A

theorem tensor_update_factor (U : Fin n → Matrix.unitaryGroup (Fin 3) ℂ)
    (i : Fin n) (V : Matrix.unitaryGroup (Fin 3) ℂ) :
    (tensorUnitary (Function.update U i V) : Mat n) =
      (tensorUnitary U : Mat n)*localMatrix i ((U i : QutritMatrix)ᴴ*(V : QutritMatrix)) := by
  classical
  rw [localMatrix_eq_product]
  change productMatrix (fun j => ((Function.update U i V) j : QutritMatrix)) =
    productMatrix (fun j => (U j : QutritMatrix))*productMatrix _
  rw [productMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self,ite_true]
    rw [← Matrix.mul_assoc,show (U i : QutritMatrix)*(U i : QutritMatrix)ᴴ = 1 from
      Unitary.coe_mul_star_self (U i),one_mul]
  · simp [hj]

theorem tensor_update_norm (U : Fin n → Matrix.unitaryGroup (Fin 3) ℂ)
    (i : Fin n) (V : Matrix.unitaryGroup (Fin 3) ℂ) :
    ‖(tensorUnitary (Function.update U i V) : Mat n)-(tensorUnitary U : Mat n)‖ =
      ‖(V : QutritMatrix)-(U i : QutritMatrix)‖ := by
  rw [tensor_update_factor]
  have he : (tensorUnitary U : Mat n)*localMatrix i ((U i : QutritMatrix)ᴴ*(V : QutritMatrix))-
      (tensorUnitary U : Mat n) =
      (tensorUnitary U : Mat n)*localMatrix i ((U i : QutritMatrix)ᴴ*((V : QutritMatrix)-(U i : QutritMatrix))) := by
    rw [Matrix.mul_sub,show (U i : QutritMatrix)ᴴ*(U i : QutritMatrix) = 1 from
      Unitary.coe_star_mul_self (U i)]
    change _ = (tensorUnitary U : Mat n)*localEmbedding i
      ((U i : QutritMatrix)ᴴ*(V : QutritMatrix)-1)
    rw [map_sub,map_one,Matrix.mul_sub,mul_one]
    rfl
  rw [he,CStarRing.norm_coe_unitary_mul,localMatrix_norm]
  change ‖((star (U i) : Matrix.unitaryGroup (Fin 3) ℂ) : QutritMatrix)*
    ((V : QutritMatrix)-(U i : QutritMatrix))‖ = _
  rw [CStarRing.norm_coe_unitary_mul]

def mixed (U V : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (S : Finset (Fin n)) :
    Fin n → Matrix.unitaryGroup (Fin 3) ℂ := fun i => if i ∈ S then V i else U i

theorem tensor_mixed_norm (U V : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (S : Finset (Fin n)) :
    ‖(tensorUnitary (mixed U V S) : Mat n)-(tensorUnitary U : Mat n)‖ ≤
      ∑ i ∈ S, ‖(V i : QutritMatrix)-(U i : QutritMatrix)‖ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have he : mixed U V ∅ = U := by
      funext i
      exact if_neg (Finset.notMem_empty i)
    rw [he]
    simp
  | @insert i S hi ih =>
    have he : mixed U V (insert i S) = Function.update (mixed U V S) i (V i) := by
      funext j
      by_cases hj : j = i <;> simp [mixed,hj,Function.update_of_ne]
    have hn := tensor_update_norm (mixed U V S) i (V i)
    rw [← he] at hn
    simp only [mixed,if_neg hi] at hn
    have ht := dist_triangle (tensorUnitary (mixed U V (insert i S)) : Mat n)
      (tensorUnitary (mixed U V S) : Mat n) (tensorUnitary U : Mat n)
    simp only [dist_eq_norm] at ht
    rw [sum_insert hi]
    linarith

theorem tensorUnitary_norm_sub_le (U V : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) :
    ‖(tensorUnitary U : Mat n)-(tensorUnitary V : Mat n)‖ ≤
      ∑ i, ‖(U i : QutritMatrix)-(V i : QutritMatrix)‖ := by
  classical
  have he : mixed V U univ = U := by
    funext i
    exact if_pos (mem_univ i)
  have h := tensor_mixed_norm V U univ
  rw [he] at h
  exact h

theorem matrixAct_sub_matrix (A B : Mat n) (ψ : StateVector n 3) :
    matrixAct (A-B) ψ = matrixAct A ψ-matrixAct B ψ := by
  apply PiLp.ext
  exact congrFun (Matrix.sub_mulVec A B (ψ : Config n 3 → ℂ))

theorem tensorUnitary_state_difference (U V : Fin n → Matrix.unitaryGroup (Fin 3) ℂ)
    (ψ : StateVector n 3) :
    ‖matrixAct (tensorUnitary U : Mat n) ψ-matrixAct (tensorUnitary V : Mat n) ψ‖ ≤
      (∑ i, ‖(U i : QutritMatrix)-(V i : QutritMatrix)‖)*‖ψ‖ := by
  rw [← matrixAct_sub_matrix]
  exact (Matrix.l2_opNorm_mulVec _ ψ).trans
    (mul_le_mul_of_nonneg_right (tensorUnitary_norm_sub_le U V) (norm_nonneg ψ))

theorem tensorUnitary_state_difference_on (U V : Fin n → Matrix.unitaryGroup (Fin 3) ℂ)
    (ψ : StateVector n 3) (hψ : ‖ψ‖ = 1) (S : Finset (Fin n))
    (hout : ∀ i, i ∉ S → U i = V i) {δ : ℝ}
    (hδ : ∀ i ∈ S, ‖(U i : QutritMatrix)-(V i : QutritMatrix)‖ ≤ δ) :
    ‖matrixAct (tensorUnitary U : Mat n) ψ-matrixAct (tensorUnitary V : Mat n) ψ‖ ≤
      S.card*δ := by
  have h := tensorUnitary_state_difference U V ψ
  rw [hψ,mul_one] at h
  refine h.trans ?_
  calc
    (∑ i, ‖(U i : QutritMatrix)-(V i : QutritMatrix)‖) =
        ∑ i ∈ S, ‖(U i : QutritMatrix)-(V i : QutritMatrix)‖ := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      rw [hout i hi,sub_self,norm_zero]
    _ ≤ ∑ _i ∈ S, δ := sum_le_sum hδ
    _ = S.card*δ := by simp

end
end AME113Results.TensorUnitaryPerturbation
