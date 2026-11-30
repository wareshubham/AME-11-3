import AME113Results.ParentChoiDephasing
import AME113Results.ParentProductMarginals
import AME113Results.TensorChoiDephasing

/-! Physical product changes of basis in the one-site Choi coordinates. -/

namespace AME113Results.ParentChoiProductBasis

open OpenQuantumProblem35 ParentOverlapMoment ParentProductMarginals
open SharedSiteTrace ChoiDephasingLoss TensorChoiDephasing
open QutritHermitianCoordinates Finset
open scoped BigOperators Matrix Kronecker

noncomputable section

def siteOptionEquiv (S : Finset (Fin 11)) (i : Fin 11) (hi : i ∈ S) :
    Option (S.erase i) ≃ S where
  toFun
    | none => ⟨i,hi⟩
    | some j => ⟨j.val,mem_of_mem_erase j.property⟩
  invFun j := if h : j.val = i then none else some ⟨j.val,mem_erase.mpr ⟨h,j.property⟩⟩
  left_inv x := by
    cases x with
    | none => simp
    | some j => simp [ne_of_mem_erase j.property]
  right_inv j := by
    dsimp only
    split_ifs with h
    · exact Subtype.ext h.symm
    · rfl

/-- The arbitrary-subset tensor matrix splits at a specified physical site. -/
theorem subProductMatrix_attach (S : Finset (Fin 11)) (i : Fin 11) (hi : i ∈ S)
    (T : Fin 11 → AME113Results.QutritMatrix)
    (a b : Fin 3) (x y : AS.ConfigOn (S.erase i) 3) :
    subProductMatrix S T (attach S i hi (a,x)) (attach S i hi (b,y)) =
      T i a b*subProductMatrix (S.erase i) T x y := by
  unfold subProductMatrix
  rw [← (siteOptionEquiv S i hi).prod_comp]
  simp only [Fintype.prod_option,siteOptionEquiv,Equiv.coe_fn_mk]
  have h (j : S.erase i) :
      attach S i hi (a,x) ⟨j.val,mem_of_mem_erase j.property⟩ = x j ∧
      attach S i hi (b,y) ⟨j.val,mem_of_mem_erase j.property⟩ = y j := by
    simp [ParentOverlapMoment.attach,ne_of_mem_erase j.property]
  simp only [attach_shared]
  simp_rw [(h _).1,(h _).2]

theorem leftMarginal_productBasis (ψ : StateVector 11 3) (B : SixSiteCuts.Cut)
    (i : Fin 11) (hi : i ∈ B.val) (T : Fin 11 → AME113Results.QutritMatrix)
    (hT : ∀ k, IsQutritUnitary (T k)) :
    leftMarginal (tripartiteState (productBasisTransform T ψ) B i hi) =
      (T i ⊗ₖ subProductMatrix (B.val.erase i) T)*
        leftMarginal (tripartiteState ψ B i hi)*
          (T i ⊗ₖ subProductMatrix (B.val.erase i) T)ᴴ := by
  let e := attach B.val i hi
  have hl (φ : StateVector 11 3) : leftMarginal (tripartiteState φ B i hi) =
      (AS.reduced B.val φ).submatrix e e := by
    ext a b
    exact (leftMarginal_eq φ B i hi a b).symm
  have ht : (subProductMatrix B.val T).submatrix e e = T i ⊗ₖ subProductMatrix (B.val.erase i) T := by
    ext a b
    exact subProductMatrix_attach B.val i hi T a.1 b.1 a.2 b.2
  rw [hl,reduced_local_unitary ψ B.val T hT]
  rw [← Matrix.submatrix_mul_equiv _ _ e e e,← Matrix.submatrix_mul_equiv _ _ e e e,
    ← Matrix.conjTranspose_submatrix,ht,← hl]

end
end AME113Results.ParentChoiProductBasis
