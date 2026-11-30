import AME113Results.ParentMarginalCoordinates
import AME113Results.SharedSiteTrace
import AME113Results.ParentNoncommutationPhysical

/-!
# First moment for physical one-site-overlap parents

An explicit tensor-coordinate equivalence places the shared site first and
the two five-site complements second and third.  The shared-site trace
contraction then applies to the actual parent operators of the AME state.
-/

namespace AME113Results.ParentOverlapMoment

open OpenQuantumProblem35 ParentHamiltonianPhysical ParentMarginalCoordinates
open SixSiteCuts Finset
open scoped BigOperators Matrix

noncomputable section

def attach (S : Finset (Fin 11)) (i : Fin 11) (hi : i ∈ S) :
    (Fin 3 × AS.ConfigOn (S.erase i) 3) ≃ AS.ConfigOn S 3 where
  toFun p j := if h : j.val = i then p.1
    else p.2 ⟨j.val, mem_erase.mpr ⟨h, j.property⟩⟩
  invFun x := (x ⟨i,hi⟩, fun j => x ⟨j.val, mem_of_mem_erase j.property⟩)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext j
      simp [ne_of_mem_erase j.property]
  right_inv x := by
    funext j
    dsimp only
    split_ifs with h
    · congr 1
      exact Subtype.ext h.symm
    · rfl

@[simp] theorem attach_shared (S : Finset (Fin 11)) (i : Fin 11) (hi : i ∈ S)
    (a : Fin 3) (j : AS.ConfigOn (S.erase i) 3) :
    attach S i hi (a,j) ⟨i,hi⟩ = a := by simp [attach]

def rightAttach (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (Fin 3 × AS.ConfigOn B.valᶜ 3) ≃ AS.ConfigOn (neighbor B i hi).val 3 where
  toFun p j := if h : j.val = i then p.1 else p.2 ⟨j.val, by
    have hj := j.property
    simp only [neighbor_val, mem_insert] at hj
    exact hj.resolve_left h⟩
  invFun x := (x ⟨i, mem_neighbor B i hi⟩,
    fun j => x ⟨j.val, by simp only [neighbor_val, mem_insert]; exact Or.inr j.property⟩)
  left_inv p := by
    apply Prod.ext
    · simp
    · funext j
      have hn : j.val ≠ i := by
        intro he
        exact (mem_compl.mp j.property) (he ▸ hi)
      simp [hn]
  right_inv x := by
    funext j
    dsimp only
    split_ifs with h
    · congr 1
      exact Subtype.ext h.symm
    · rfl

theorem neighbor_compl (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (neighbor B i hi).valᶜ = B.val.erase i := by
  ext j
  simp [mem_erase]

def outerConfigEquiv (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    AS.ConfigOn (B.val.erase i) 3 ≃ AS.ConfigOn (neighbor B i hi).valᶜ 3 where
  toFun x j := x ⟨j.val, by rw [← neighbor_compl B i hi]; exact j.property⟩
  invFun x j := x ⟨j.val, by rw [neighbor_compl B i hi]; exact j.property⟩
  left_inv x := rfl
  right_inv x := rfl

def tripleEquiv (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (Fin 3 × AS.ConfigOn (B.val.erase i) 3 × AS.ConfigOn B.valᶜ 3) ≃ Config 11 3 :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (attach B.val i hi) (Equiv.refl _)).trans (AS.splitEquiv B.val))

theorem triple_left (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (a : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3) :
    tripleEquiv B i hi (a,j,k) = AS.splice B.val (attach B.val i hi (a,j)) k := rfl

@[simp] theorem triple_shared (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (a : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3) :
    tripleEquiv B i hi (a,j,k) i = a := by
  rw [triple_left]
  simp [AS.splice, hi]

theorem triple_right (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (a : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3) :
    tripleEquiv B i hi (a,j,k) =
      AS.splice (neighbor B i hi).val (rightAttach B i hi (a,k)) (outerConfigEquiv B i hi j) := by
  rw [triple_left]
  funext l
  by_cases hli : l = i
  · subst l
    simp [AS.splice, hi, attach, rightAttach]
    change a = if h : i = i then a else k ⟨i, _⟩
    rw [dif_pos rfl]
  · by_cases hlB : l ∈ B.val
    · simp [AS.splice, attach, outerConfigEquiv, hli, hlB]
      rfl
    · simp [AS.splice, rightAttach, hli, hlB]
      change k ⟨l, _⟩ = if h : l = i then a else k ⟨l, _⟩
      simp [hli]

theorem replace_shared (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (a b : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3) :
    (fun l => if l = i then b else tripleEquiv B i hi (a,j,k) l) =
      tripleEquiv B i hi (b,j,k) := by
  funext l
  by_cases hli : l = i
  · subst l
    simp
  · by_cases hlB : l ∈ B.val <;>
      simp [triple_left, AS.splice, attach, hli, hlB]

def tripartiteState (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    Fin 3 × AS.ConfigOn (B.val.erase i) 3 × AS.ConfigOn B.valᶜ 3 → ℂ :=
  fun t => ψ (tripleEquiv B i hi t)

theorem leftMarginal_eq (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (x y : Fin 3 × AS.ConfigOn (B.val.erase i) 3) :
    AS.reduced B.val ψ (attach B.val i hi x) (attach B.val i hi y) =
      SharedSiteTrace.leftMarginal (tripartiteState ψ B i hi) x y := rfl

theorem rightMarginal_eq (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (x y : Fin 3 × AS.ConfigOn B.valᶜ 3) :
    AS.reduced (neighbor B i hi).val ψ (rightAttach B i hi x) (rightAttach B i hi y) =
      SharedSiteTrace.rightMarginal (tripartiteState ψ B i hi) x y := by
  symm
  unfold SharedSiteTrace.rightMarginal tripartiteState
  simp_rw [triple_right]
  exact (outerConfigEquiv B i hi).sum_comp
    (fun z => ψ (AS.splice (neighbor B i hi).val (rightAttach B i hi x) z) *
      star (ψ (AS.splice (neighbor B i hi).val (rightAttach B i hi y) z)))

/-- The shared qutrit marginal is derived from the physical AME state. -/
theorem sharedMarginal_ame {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    SharedSiteTrace.sharedMarginal (tripartiteState ψ B i hi) = (1/3 : ℂ) • 1 := by
  ext a b
  let x := tripleEquiv B i hi (a, fun _ => 0, fun _ => 0)
  let y := tripleEquiv B i hi (b, fun _ => 0, fun _ => 0)
  have hr (a' : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3) :
      (fun l => if l = i then y l else tripleEquiv B i hi (a',j,k) l) =
        tripleEquiv B i hi (b,j,k) := by
    rw [← replace_shared B i hi a' b j k]
    funext l
    by_cases hli : l = i
    · subst l
      simp [y]
    · simp [hli]
  have h := AS.ame_pinned hψ {i} (by simp) x y
  unfold AS.pinnedEntry at h
  rw [← (tripleEquiv B i hi).sum_comp] at h
  simp only [Fintype.sum_prod_type, mem_singleton, forall_eq, card_singleton, pow_one] at h
  simp_rw [hr] at h
  simp only [x, y, triple_shared] at h
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true] at h
  simpa only [SharedSiteTrace.sharedMarginal, tripartiteState, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero] using h

theorem parent_left_submatrix (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (parentProjector ψ B).submatrix (tripleEquiv B i hi) (tripleEquiv B i hi) =
      SharedSiteTrace.liftLeft ((243 : ℂ) •
        SharedSiteTrace.leftMarginal (tripartiteState ψ B i hi)) := by
  ext x y
  rcases x with ⟨a,j,k⟩
  rcases y with ⟨b,j',k'⟩
  rw [parentProjector_eq_liftReduced]
  change (243 : ℂ) * liftReduced B.val ψ (tripleEquiv B i hi (a,j,k))
    (tripleEquiv B i hi (b,j',k')) = _
  rw [triple_left, triple_left, liftReduced, liftLocal_apply_splice, leftMarginal_eq]
  by_cases h : k = k' <;> simp [SharedSiteTrace.liftLeft, h]

theorem parent_right_submatrix (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (parentProjector ψ (neighbor B i hi)).submatrix (tripleEquiv B i hi) (tripleEquiv B i hi) =
      SharedSiteTrace.liftRight ((243 : ℂ) •
        SharedSiteTrace.rightMarginal (tripartiteState ψ B i hi)) := by
  ext x y
  rcases x with ⟨a,j,k⟩
  rcases y with ⟨b,j',k'⟩
  rw [parentProjector_eq_liftReduced]
  change (243 : ℂ) * liftReduced (neighbor B i hi).val ψ (tripleEquiv B i hi (a,j,k))
    (tripleEquiv B i hi (b,j',k')) = _
  rw [triple_right, triple_right, liftReduced, liftLocal_apply_splice, rightMarginal_eq]
  by_cases h : j = j'
  · simp [SharedSiteTrace.liftRight, h]
  · simp [SharedSiteTrace.liftRight, h]
    split_ifs with he
    · exact False.elim (h ((outerConfigEquiv B i hi).injective he))
    · exact if_neg he

theorem parent_overlap_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    Matrix.trace (parentProjector ψ B * parentProjector ψ (neighbor B i hi)) = 19683 := by
  let e := tripleEquiv B i hi
  have hre : Matrix.trace ((parentProjector ψ B * parentProjector ψ (neighbor B i hi)).submatrix e e) =
      Matrix.trace (parentProjector ψ B * parentProjector ψ (neighbor B i hi)) :=
    e.sum_comp (fun x => (parentProjector ψ B * parentProjector ψ (neighbor B i hi)) x x)
  rw [← hre, ← Matrix.submatrix_mul_equiv _ _ e e e]
  rw [parent_left_submatrix, parent_right_submatrix]
  exact SharedSiteTrace.qutrit_parent_first_moment _ (sharedMarginal_ame hψ B i hi)

end
end AME113Results.ParentOverlapMoment
