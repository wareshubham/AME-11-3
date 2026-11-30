import AME113Results.QutritBlockRounding
import AME113Results.CoordinateDephasing
import AME113Results.ParentPartialTrace
import AME113Results.ParentMarginalCoordinates
import AME113Results.ParentOverlapMoment

/-! Actual qutrit blocks after dephasing five sites of a six-site AME support. -/

namespace AME113Results.ParentQuantumBlocks

open OpenQuantumProblem35 SixSiteCuts ParentHamiltonianPhysical ParentMarginalCoordinates
open ParentOverlapMoment ParentPartialTrace CoordinateDephasing QutritLatinAssignment
open QutritTopRay Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

/-- An arbitrary ordering of the five measured sites, with the sixth fixed. -/
def otherSites (B : Cut) (k : Fin 11) (hk : k ∈ B.val) : Fin 5 ≃ (B.val.erase k) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_coe,card_erase_of_mem hk,B.property])

def otherConfig (B : Cut) (k : Fin 11) (hk : k ∈ B.val) :
    String5 ≃ AS.ConfigOn (B.val.erase k) 3 where
  toFun x j := x ((otherSites B k hk).symm j)
  invFun x j := x (otherSites B k hk j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

def blockCoordinates (B : Cut) (k : Fin 11) (hk : k ∈ B.val) :
    (String5 × Fin 3) ≃ AS.ConfigOn B.val 3 :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (otherConfig B k hk)).trans (attach B.val k hk))

def fullConfig (B : Cut) (k : Fin 11) (hk : k ∈ B.val) (x : String5) (a : Fin 3) :
    Config 11 3 := AS.splice B.val (blockCoordinates B k hk (x,a)) (fun _ => 0)

@[simp] theorem fullConfig_shared (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (a : Fin 3) : fullConfig B k hk x a k = a := by
  simp [fullConfig,blockCoordinates,AS.splice,hk]

@[simp] theorem fullConfig_other (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (a : Fin 3) (j : Fin 5) :
    fullConfig B k hk x a (otherSites B k hk j) = x j := by
  have hjB := mem_of_mem_erase (otherSites B k hk j).property
  have hjk := ne_of_mem_erase (otherSites B k hk j).property
  simp [fullConfig,blockCoordinates,AS.splice,ParentOverlapMoment.attach,otherConfig,hjB,hjk]

@[simp] theorem fullConfig_outside (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (a : Fin 3) (j : Fin 11) (hj : j ∉ B.val) :
    fullConfig B k hk x a j = 0 := by simp [fullConfig,AS.splice,hj]

theorem fullConfig_update_shared (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (a b : Fin 3) :
    Function.update (fullConfig B k hk x a) k b = fullConfig B k hk x b := by
  funext j
  by_cases hjk : j = k
  · subst j
    simp
  · by_cases hjB : j ∈ B.val
    · let q : B.val.erase k := ⟨j,mem_erase.mpr ⟨hjk,hjB⟩⟩
      obtain ⟨l,hl⟩ := (otherSites B k hk).surjective q
      have hj : (otherSites B k hk l).val = j := congrArg Subtype.val hl
      rw [Function.update_of_ne hjk,← hj]
      simp
    · simp [hjk,fullConfig_outside B k hk x a j hjB,fullConfig_outside B k hk x b j hjB]

theorem fullConfig_update_other (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (a c : Fin 3) (i : Fin 5) :
    fullConfig B k hk (Function.update x i c) a =
      Function.update (fullConfig B k hk x a) (otherSites B k hk i) c := by
  funext j
  have hik := ne_of_mem_erase (otherSites B k hk i).property
  by_cases hjk : j = k
  · subst j
    simp [Ne.symm hik]
  · by_cases hjB : j ∈ B.val
    · let q : B.val.erase k := ⟨j,mem_erase.mpr ⟨hjk,hjB⟩⟩
      obtain ⟨l,hl⟩ := (otherSites B k hk).surjective q
      have hj : (otherSites B k hk l).val = j := congrArg Subtype.val hl
      rw [← hj]
      by_cases hli : l = i
      · subst l
        simp
      · have hneq : (otherSites B k hk l).val ≠ (otherSites B k hk i).val := by
          intro he
          exact hli ((otherSites B k hk).injective (Subtype.ext he))
        simp [hli,hneq]
    · have hji : j ≠ (otherSites B k hk i).val := by
        intro he
        exact hjB (he ▸ mem_of_mem_erase (otherSites B k hk i).property)
      simp [hji,fullConfig_outside B k hk (Function.update x i c) a j hjB,
        fullConfig_outside B k hk x a j hjB]

def supportOn (ψ : StateVector 11 3) (B : Cut) :
    Matrix (AS.ConfigOn B.val 3) (AS.ConfigOn B.val 3) ℂ := (243 : ℂ) • AS.reduced B.val ψ

def blockedSupport (ψ : StateVector 11 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val) :
    Matrix (String5 × Fin 3) (String5 × Fin 3) ℂ :=
  (supportOn ψ B).submatrix (blockCoordinates B k hk) (blockCoordinates B k hk)

def parentBlock (ψ : StateVector 11 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) : QutritMatrix := diagonalBlock (blockedSupport ψ B k hk) x

theorem supportOn_idempotent {ψ : StateVector 11 3} (hψ : IsAME ψ) (B : Cut) :
    supportOn ψ B*supportOn ψ B = supportOn ψ B := by
  let e := lastConfigEquiv B
  have he : (supportOn ψ B).submatrix e e = sixSupport ψ (cutPermutation B) := by
    ext a b
    simp only [supportOn,sixSupport,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
      sixMarginal_eq_reduced]
    rfl
  have hm : (supportOn ψ B*supportOn ψ B).submatrix e e = (supportOn ψ B).submatrix e e := by
    rw [← Matrix.submatrix_mul_equiv _ _ e e e,he]
    exact sixSupport_idempotent hψ _
  ext a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  exact congrFun (congrFun hm x) y

theorem blockedSupport_positive (ψ : StateVector 11 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val) :
    (blockedSupport ψ B k hk).PosSemidef := by
  have hp : (supportOn ψ B).PosSemidef :=
    (reduced_posSemidef B.val ψ).smul (by norm_num : (0 : ℂ) ≤ 243)
  exact hp.submatrix _

theorem blockedSupport_idempotent {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (k : Fin 11) (hk : k ∈ B.val) :
    blockedSupport ψ B k hk*blockedSupport ψ B k hk = blockedSupport ψ B k hk := by
  rw [blockedSupport,Matrix.submatrix_mul_equiv,supportOn_idempotent hψ]

theorem parentBlock_positive (ψ : StateVector 11 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) : (parentBlock ψ B k hk x).PosSemidef := by
  have hp : (supportOn ψ B).PosSemidef :=
    (reduced_posSemidef B.val ψ).smul (by norm_num : (0 : ℂ) ≤ 243)
  exact diagonalBlock_positive _ (hp.submatrix _) x

theorem parentBlock_pinned (ψ : StateVector 11 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (x : String5) (a b : Fin 3) :
    parentBlock ψ B k hk x a b =
      243*crossPinned B.val ψ ψ (fullConfig B k hk x a) (fullConfig B k hk x b) := by
  rw [crossPinned_eq]
  simp only [fullConfig,AS.splice_mem,parentBlock,diagonalBlock,blockedSupport,supportOn,
    Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul]
  rfl

/-- Each actual qutrit block has trace one by the flat marginal on the five
measured sites. -/
theorem parentBlock_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (k : Fin 11) (hk : k ∈ B.val) (x : String5) :
    Matrix.trace (parentBlock ψ B k hk x) = 1 := by
  have hpt := crossPinned_insert_trace (B.val.erase k) (j := k) (by simp)
    ψ ψ (fullConfig B k hk x 0) (fullConfig B k hk x 0)
  rw [insert_erase hk] at hpt
  simp_rw [fullConfig_update_shared] at hpt
  have ha := AS.ame_pinned hψ (B.val.erase k)
    (by rw [card_erase_of_mem hk,B.property])
    (fullConfig B k hk x 0) (fullConfig B k hk x 0)
  change crossPinned (B.val.erase k) ψ ψ _ _ = _ at ha
  simp only [card_erase_of_mem hk,B.property] at ha
  change (∑ a, parentBlock ψ B k hk x a a) = 1
  simp_rw [parentBlock_pinned]
  rw [← mul_sum,← hpt,ha]
  norm_num

/-- The blocks on every measured-site line sum exactly to the qutrit identity,
again as a consequence of an actual five-site AME marginal. -/
theorem parentBlock_line_sum {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (k : Fin 11) (hk : k ∈ B.val) (x : String5) (i : Fin 5) :
    (∑ c : Fin 3, parentBlock ψ B k hk (Function.update x i c)) = 1 := by
  let j := (otherSites B k hk i).val
  have hjB : j ∈ B.val := mem_of_mem_erase (otherSites B k hk i).property
  have hjk : j ≠ k := ne_of_mem_erase (otherSites B k hk i).property
  ext a b
  simp only [Matrix.sum_apply,Matrix.one_apply]
  simp_rw [parentBlock_pinned,fullConfig_update_other]
  rw [← mul_sum]
  have hpt := crossPinned_insert_trace (B.val.erase j) (j := j) (by simp)
    ψ ψ (fullConfig B k hk x a) (fullConfig B k hk x b)
  rw [insert_erase hjB] at hpt
  rw [← hpt]
  have ha := AS.ame_pinned hψ (B.val.erase j)
    (by rw [card_erase_of_mem hjB,B.property])
    (fullConfig B k hk x a) (fullConfig B k hk x b)
  change crossPinned (B.val.erase j) ψ ψ _ _ = _ at ha
  have he : (∀ l ∈ B.val.erase j, fullConfig B k hk x a l = fullConfig B k hk x b l) ↔ a = b := by
    constructor
    · intro h
      simpa using h k (mem_erase.mpr ⟨Ne.symm hjk,hk⟩)
    · rintro rfl
      simp
  rw [ha]
  simp only [he,card_erase_of_mem hjB,B.property]
  by_cases hab : a = b <;> norm_num [hab]

theorem parentBlock_deficit_eq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (k : Fin 11) (hk : k ∈ B.val) :
    (∑ x, QutritBlockRounding.purityDefect (parentBlock ψ B k hk x)) =
      blockLoss (blockedSupport ψ B k hk) :=
  projection_block_deficit _ (blockedSupport_positive ψ B k hk).isHermitian
    (blockedSupport_idempotent hψ B k hk) (parentBlock_trace hψ B k hk)

end
end AME113Results.ParentQuantumBlocks
