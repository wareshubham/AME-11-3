import AME113Results.ParentQuantumBlocks
import AME113Results.ParentChoiProductBasis
import AME113Results.MatrixEntryDephasing

/-! The five actual local Cartan dephasings produce the quantum Latin blocks. -/

namespace AME113Results.ParentLocalDephasing

open OpenQuantumProblem35 SixSiteCuts ParentQuantumBlocks ParentOverlapMoment
open ParentChoiDephasing ParentChoiProductBasis ParentProductMarginals ParentCommutatorGram
open SharedSiteTrace ChoiDephasingLoss TensorChoiDephasing MatrixEntryDephasing
open CoordinateDephasing QutritLatinAssignment QutritBlockRounding Finset
open scoped BigOperators Matrix Kronecker ComplexOrder

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The matrix-entry loss on an ordered measured coordinate is precisely the
physical Choi loss on that same site. -/
theorem coordinateLoss_eq_parentChoiLoss (ψ : StateVector 11 3) (B : Cut)
    (k : Fin 11) (hk : k ∈ B.val) (i : Fin 5) :
    coordinateLoss (blockedSupport ψ B k hk) i =
      parentChoiLoss ψ B (otherSites B k hk i)
        (mem_of_mem_erase (otherSites B k hk i).property) 1 := by
  let l := (otherSites B k hk i).val
  have hl : l ∈ B.val := mem_of_mem_erase (otherSites B k hk i).property
  let e := (blockCoordinates B k hk).trans (attach B.val l hl).symm
  let A := (243 : ℂ) • leftMarginal (tripartiteState ψ B l hl)
  have hA : blockedSupport ψ B k hk = A.submatrix e e := by
    ext x y
    change 243*AS.reduced B.val ψ (blockCoordinates B k hk x) (blockCoordinates B k hk y) =
      243*leftMarginal (tripartiteState ψ B l hl) (e x) (e y)
    rw [← leftMarginal_eq ψ B l hl]
    simp [e]
  have hf : (fun p : String5 × Fin 3 => p.1 i) = Prod.fst ∘ e := by
    funext p
    change p.1 i = (blockCoordinates B k hk p) ⟨l,hl⟩
    have h := fullConfig_other B k hk p.1 p.2 i
    exact h.symm.trans (AS.splice_mem B.val (blockCoordinates B k hk p) (fun _ => 0) ⟨l,hl⟩)
  rw [coordinateLoss_entryLoss,hA,hf,entryLoss_reindex]
  exact (input_loss_identity _).symm

def transposedBases (U : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) :
    Fin 11 → AME113Results.QutritMatrix := fun i => (U i : AME113Results.QutritMatrix)ᵀ

theorem transposedBases_unitary (U : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) (i : Fin 11) :
    IsQutritUnitary (transposedBases U i) := by
  let V := Matrix.UnitaryGroup.transpose (U i)
  exact ⟨Unitary.coe_mul_star_self V,Unitary.coe_star_mul_self V⟩

/-- Simultaneous basis changes on all sites preserve the chosen single-site
loss, because the other five sites conjugate each output block unitarily. -/
theorem parentChoiLoss_productBasis (ψ : StateVector 11 3) (B : Cut)
    (i : Fin 11) (hi : i ∈ B.val) (U : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) :
    parentChoiLoss (productBasisTransform (transposedBases U) ψ) B i hi 1 =
      parentChoiLoss ψ B i hi (U i) := by
  let V : Matrix.unitaryGroup (AS.ConfigOn (B.val.erase i) 3) ℂ :=
    ⟨subProductMatrix (B.val.erase i) (transposedBases U),Matrix.mem_unitaryGroup_iff'.mpr
      (subProductMatrix_col_unitary _ _ (transposedBases_unitary U))⟩
  unfold parentChoiLoss
  rw [leftMarginal_productBasis ψ B i hi _ (transposedBases_unitary U),basisBlockLoss]
  simp only [basisBlock_one]
  exact transformed_input_loss _ (U i) V

/-- Five small incident deficits yield actual positive trace-one quantum
Latin blocks of total impurity at most `810η/(1−η)`. -/
theorem exists_small_block_basis {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (k : Fin 11) (hk : k ∈ B.val) (η : ℝ) (hη : η < 1)
    (hδ : ∀ i : Fin 5, gramDeficit ψ B (otherSites B k hk i)
      (mem_of_mem_erase (otherSites B k hk i).property) ≤ η) :
    ∃ U : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ,
      (∑ x, purityDefect (parentBlock (productBasisTransform (transposedBases U) ψ) B k hk x)) ≤
        810*η/(1-η) := by
  have he (i : Fin 5) := exists_parent_dephasing_basis_le hψ B (otherSites B k hk i)
    (mem_of_mem_erase (otherSites B k hk i).property) η hη (hδ i)
  choose W hW using he
  let U : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ := fun j =>
    if hj : j ∈ B.val.erase k then W ((otherSites B k hk).symm ⟨j,hj⟩) else 1
  have hu (i : Fin 5) : U (otherSites B k hk i) = W i := by
    dsimp only [U]
    rw [dif_pos (otherSites B k hk i).property]
    simp
  let φ := productBasisTransform (transposedBases U) ψ
  have hφ : IsAME φ := isAME_productBasisTransform hψ _ (transposedBases_unitary U)
  refine ⟨U,?_⟩
  rw [parentBlock_deficit_eq hφ B k hk]
  have hc (i : Fin 5) : coordinateLoss (blockedSupport φ B k hk) i ≤ 162*η/(1-η) := by
    rw [coordinateLoss_eq_parentChoiLoss,parentChoiLoss_productBasis,hu]
    exact hW i
  calc
    _ ≤ ∑ i : Fin 5, coordinateLoss (blockedSupport φ B k hk) i := blockLoss_le_sum_coordinateLoss _
    _ ≤ ∑ _i : Fin 5, 162*η/(1-η) := sum_le_sum fun i _ => hc i
    _ = _ := by simp; ring

end
end AME113Results.ParentLocalDephasing
