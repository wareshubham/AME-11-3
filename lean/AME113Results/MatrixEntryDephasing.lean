import AME113Results.CoordinateDephasing
import AME113Results.ParentChoiDephasing

/-! Reindexing identities for physical one-site dephasing losses. -/

namespace AME113Results.MatrixEntryDephasing

open CoordinateDephasing ComplementaryChoiGram ChoiDephasingLoss ChoiSchwarz Finset
open scoped BigOperators Matrix

noncomputable section

variable {α β κ : Type*} [Fintype α] [Fintype β]

def entryLoss (P : Matrix α α ℂ) (f : α → κ) : ℝ := by
  classical
  exact ∑ x, ∑ y, if f x = f y then 0 else ‖P x y‖^2

theorem entryLoss_reindex (P : Matrix β β ℂ) (f : β → κ) (e : α ≃ β) :
    entryLoss (P.submatrix e e) (f ∘ e) = entryLoss P f := by
  classical
  unfold entryLoss
  simp only [Matrix.submatrix_apply,Function.comp_apply]
  calc
    _ = ∑ x : α, ∑ y : β, if f (e x) = f y then 0 else ‖P (e x) y‖^2 := by
      apply sum_congr rfl
      intro x _
      exact e.sum_comp (fun y : β => if f (e x) = f y then (0 : ℝ) else ‖P (e x) y‖^2)
    _ = _ := e.sum_comp (fun x : β => ∑ y : β,
      if f x = f y then (0 : ℝ) else ‖P x y‖^2)

theorem entryLoss_smul (P : Matrix α α ℂ) (f : α → κ) (c : ℂ) :
    entryLoss (c • P) f = ‖c‖^2*entryLoss P f := by
  classical
  unfold entryLoss
  simp only [mul_sum,Matrix.smul_apply,smul_eq_mul,norm_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : f x = f y <;> simp [h,mul_pow]

variable {J : Type*} [Fintype J]

theorem entryLoss_first (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ) :
    entryLoss A Prod.fst = ∑ a, ∑ b, if a = b then 0 else frobeniusSquared (block A a b) := by
  classical
  simp only [entryLoss,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hab : a = b
  · simp [hab]
  · simp only [if_neg hab]
    rfl

omit [Fintype J] in
@[simp] theorem basisBlock_one (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ) (a b : Fin 3) :
    basisBlock A 1 a b = block A a b := by
  ext j l
  simp [basisBlock,choiAction,rotatedUnit,block,Matrix.single,ite_and]

theorem input_loss_identity (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ) :
    basisBlockLoss A 1 = entryLoss ((243 : ℂ) • A) Prod.fst := by
  rw [entryLoss_smul,entryLoss_first]
  unfold basisBlockLoss
  simp_rw [basisBlock_one,trace_adjoint_eq_frobenius]
  norm_num

variable {I : Type*} [Fintype I] [Fintype (I → Fin 3)]

omit [Fintype I] in
theorem coordinateLoss_entryLoss (P : Matrix ((I → Fin 3) × J) ((I → Fin 3) × J) ℂ)
    (i : I) : coordinateLoss P i = entryLoss P (fun p => p.1 i) := by
  classical
  simp only [coordinateLoss,entryLoss,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro b _
  by_cases h : x i = y i <;> simp [h]

end
end AME113Results.MatrixEntryDephasing
