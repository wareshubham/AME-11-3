import AME113Results.ParentBlockBasis
import AME113Results.DiagonalTernaryParity

/-! Physical coordinates for the affine parity equation obtained from quantum Latin rounding. -/

namespace AME113Results.ParentParityCoordinates

open OpenQuantumProblem35 SixSiteCuts ParentQuantumBlocks ParentChoiProductBasis
open ParentOverlapMoment DiagonalTernaryParity Finset QutritLatinAssignment
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

def cutSlopes (B : Cut) (k : Fin 11) (hk : k ∈ B.val) (a : Fin 5 → Trit) : Fin 11 → Trit :=
  fun j => if j = k then -1 else if hj : j ∈ B.val.erase k then
    a ((otherSites B k hk).symm ⟨j,hj⟩) else 0

@[simp] theorem cutSlopes_shared (B : Cut) (k : Fin 11) (hk : k ∈ B.val) (a : Fin 5 → Trit) :
    cutSlopes B k hk a k = -1 := by simp [cutSlopes]

@[simp] theorem cutSlopes_other (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (a : Fin 5 → Trit) (i : Fin 5) : cutSlopes B k hk a (otherSites B k hk i) = a i := by
  dsimp only [cutSlopes]
  rw [if_neg (ne_of_mem_erase (otherSites B k hk i).property),
    dif_pos (otherSites B k hk i).property]
  simp

theorem cutSlopes_outside (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (a : Fin 5 → Trit) (j : Fin 11) (hj : j ∉ B.val) : cutSlopes B k hk a j = 0 := by
  have hjk : j ≠ k := by rintro rfl; exact hj hk
  have hje : j ∉ B.val.erase k := fun he => hj (mem_of_mem_erase he)
  simp [cutSlopes,hjk,hje]

theorem cutSlopes_nonzero (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (a : Fin 5 → Trit) (ha : ∀ i, a i ≠ 0) (j : Fin 11) (hj : j ∈ B.val) :
    cutSlopes B k hk a j ≠ 0 := by
  by_cases hjk : j = k
  · subst j
    simp
  · dsimp only [cutSlopes]
    rw [if_neg hjk,dif_pos (mem_erase.mpr ⟨hjk,hj⟩)]
    exact ha _

theorem sum_cutSlopes (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (a : Fin 5 → Trit) (z : Fin 11 → Trit) :
    (∑ j, coordinateProduct (cutSlopes B k hk a j) (z j)) =
      -z k+∑ i, a i*z (otherSites B k hk i) := by
  let g : Fin 11 → Trit := fun j => coordinateProduct (cutSlopes B k hk a j) (z j)
  have hout : (∑ j ∈ B.valᶜ, g j) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [show g j = coordinateProduct 0 (z j) by
      dsimp only [g]; rw [cutSlopes_outside B k hk a j (mem_compl.mp hj)]]
    exact zero_mul _
  change (∑ j, g j) = _
  calc
    _ = (∑ j ∈ B.val, g j)+(∑ j ∈ B.valᶜ, g j) := (sum_add_sum_compl B.val g).symm
    _ = ∑ j ∈ B.val, g j := by rw [hout,add_zero]
    _ = ∑ j : B.val, g j := (sum_coe_sort B.val g).symm
    _ = g k+∑ j : B.val.erase k, g j := by
      rw [← (siteOptionEquiv B.val k hk).sum_comp]
      simp only [Fintype.sum_option,siteOptionEquiv,Equiv.coe_fn_mk]
    _ = g k+∑ i : Fin 5, g (otherSites B k hk i) := by
      exact congrArg (fun t : Trit => g k+t)
        ((otherSites B k hk).sum_comp (fun j : B.val.erase k => g j)).symm
    _ = _ := by
      simp only [g,cutSlopes_shared,cutSlopes_other,coordinateProduct]
      change ((-1 : Trit)*z k)+(∑ i, a i*z (otherSites B k hk i)) = _
      rw [neg_one_mul]

@[simp] theorem blockCoordinates_shared (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (b : Fin 3) : blockCoordinates B k hk (x,b) ⟨k,hk⟩ = b := by
  simp [blockCoordinates]

@[simp] theorem blockCoordinates_other (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (b : Fin 3) (i : Fin 5) :
    blockCoordinates B k hk (x,b)
      ⟨otherSites B k hk i,mem_of_mem_erase (otherSites B k hk i).property⟩ = x i := by
  exact (AS.splice_mem B.val (blockCoordinates B k hk (x,b)) (fun _ => 0)
    ⟨otherSites B k hk i,mem_of_mem_erase (otherSites B k hk i).property⟩).symm.trans
      (fullConfig_other B k hk x b i)

theorem affine_phase_on_block (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (a : Fin 5 → Trit) (f : (Fin 5 → Trit) → Trit)
    (hf : ∀ x, f x = f 0+∑ i, a i*x i)
    (x : Fin 5 → Trit) (b : Trit) (z : AS.ConfigOn B.valᶜ 3) :
    f 0+∑ j, coordinateProduct (cutSlopes B k hk a j)
      (AS.splice B.val (blockCoordinates B k hk (x,b)) z j) = f x-b := by
  rw [sum_cutSlopes]
  have hkval : AS.splice B.val (blockCoordinates B k hk (x,b)) z k = b := by
    exact (AS.splice_mem B.val _ z ⟨k,hk⟩).trans (blockCoordinates_shared B k hk x b)
  have hival (i : Fin 5) :
      AS.splice B.val (blockCoordinates B k hk (x,b)) z (otherSites B k hk i) = x i := by
    exact (AS.splice_mem B.val _ z
      ⟨otherSites B k hk i,mem_of_mem_erase (otherSites B k hk i).property⟩).trans
        (blockCoordinates_other B k hk x b i)
  simp only [hkval,hival]
  rw [hf x]
  ring

end
end AME113Results.ParentParityCoordinates
