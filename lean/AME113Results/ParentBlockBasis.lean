import AME113Results.ParentLocalDephasing

/-! Changing the remaining qutrit basis in the actual quantum Latin blocks. -/

namespace AME113Results.ParentBlockBasis

open OpenQuantumProblem35 SixSiteCuts ParentQuantumBlocks ParentChoiProductBasis
open ParentProductMarginals ParentOverlapMoment CoordinateDephasing Finset QutritLatinAssignment
open scoped BigOperators Matrix Kronecker

noncomputable section

set_option backward.isDefEq.respectTransparency false

def singleSiteBasis (k : Fin 11) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    Fin 11 → AME113Results.QutritMatrix := fun j => if j = k then U else 1

theorem singleSiteBasis_unitary (k : Fin 11) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (j : Fin 11) : IsQutritUnitary (singleSiteBasis k U j) := by
  unfold singleSiteBasis
  split_ifs
  · exact ⟨Unitary.coe_mul_star_self U,Unitary.coe_star_mul_self U⟩
  · simp [IsQutritUnitary]

theorem subProductMatrix_eq_one (S : Finset (Fin 11)) (T : Fin 11 → AME113Results.QutritMatrix)
    (hT : ∀ i ∈ S, T i = 1) : subProductMatrix S T = 1 := by
  classical
  ext x y
  change (∏ i : S, T i (x i) (y i)) = _
  simp only [hT _ (Subtype.property _),Matrix.one_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    rw [if_neg hxy]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem blockedSupport_productBasis (ψ : StateVector 11 3) (B : Cut)
    (k : Fin 11) (hk : k ∈ B.val) (T : Fin 11 → AME113Results.QutritMatrix)
    (hT : ∀ i, IsQutritUnitary (T i)) :
    let A := (subProductMatrix B.val T).submatrix (blockCoordinates B k hk) (blockCoordinates B k hk)
    blockedSupport (productBasisTransform T ψ) B k hk = A*blockedSupport ψ B k hk*Aᴴ := by
  have hs : supportOn (productBasisTransform T ψ) B =
      subProductMatrix B.val T*supportOn ψ B*(subProductMatrix B.val T)ᴴ := by
    simp only [supportOn,reduced_local_unitary ψ B.val T hT,Matrix.mul_smul,Matrix.smul_mul]
  dsimp only
  rw [blockedSupport,hs]
  rw [← Matrix.submatrix_mul_equiv _ _ (blockCoordinates B k hk) (blockCoordinates B k hk)
    (blockCoordinates B k hk)]
  rw [← Matrix.submatrix_mul_equiv _ _ (blockCoordinates B k hk) (blockCoordinates B k hk)
    (blockCoordinates B k hk),← Matrix.conjTranspose_submatrix]
  rfl

theorem singleSite_block_matrix (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    (subProductMatrix B.val (singleSiteBasis k U)).submatrix
      (blockCoordinates B k hk) (blockCoordinates B k hk) =
        (1 : Matrix String5 String5 ℂ) ⊗ₖ (U : AME113Results.QutritMatrix) := by
  have ho : subProductMatrix (B.val.erase k) (singleSiteBasis k U) = 1 := by
    apply subProductMatrix_eq_one
    intro i hi
    simp [singleSiteBasis,ne_of_mem_erase hi]
  ext p q
  change subProductMatrix B.val (singleSiteBasis k U)
      (attach B.val k hk (p.2,otherConfig B k hk p.1))
      (attach B.val k hk (q.2,otherConfig B k hk q.1)) = _
  rw [subProductMatrix_attach,ho]
  simp [singleSiteBasis,Matrix.kroneckerMap_apply,Matrix.one_apply,mul_comm]

theorem diagonalBlock_conjugate {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix (I × Fin 3) (I × Fin 3) ℂ) (U : AME113Results.QutritMatrix) (x : I) :
    diagonalBlock (((1 : Matrix I I ℂ) ⊗ₖ U)*P*((1 : Matrix I I ℂ) ⊗ₖ U)ᴴ) x =
      U*diagonalBlock P x*Uᴴ := by
  ext a b
  simp only [diagonalBlock,Matrix.submatrix_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply]
  simp only [ite_mul,zero_mul,one_mul,mul_zero,apply_ite,star_zero,
    sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true]

theorem parentBlock_singleSiteBasis (ψ : StateVector 11 3) (B : Cut)
    (k : Fin 11) (hk : k ∈ B.val) (U : Matrix.unitaryGroup (Fin 3) ℂ) (x : String5) :
    parentBlock (productBasisTransform (singleSiteBasis k U) ψ) B k hk x =
      (U : AME113Results.QutritMatrix)*parentBlock ψ B k hk x*(U : AME113Results.QutritMatrix)ᴴ := by
  unfold parentBlock
  rw [blockedSupport_productBasis ψ B k hk _ (singleSiteBasis_unitary k U),singleSite_block_matrix]
  exact diagonalBlock_conjugate _ _ _

end
end AME113Results.ParentBlockBasis
