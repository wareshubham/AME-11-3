import AME113Results.SixSiteCuts
import Mathlib.Logic.Relation

/-!
# Connectivity and parity propagation on the physical cut graph

A single-element exchange between six-sets can be implemented by two
one-overlap edges.  Therefore every two vertices are joined by an even-length
walk.  This gives both connectivity and the nonbipartite propagation property
needed for the parent-Hamiltonian groundspace argument.
-/

namespace AME113Results.SixSiteCuts

open Finset

def Adj (B C : Cut) : Prop := (B.val ∩ C.val).card = 1

instance (B C : Cut) : Decidable (Adj B C) := inferInstanceAs (Decidable (_ = _))

theorem adj_neighbor (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : Adj B (neighbor B i hi) := by
  rw [Adj, intersect_neighbor, card_singleton]

theorem adj_symm {B C : Cut} (h : Adj B C) : Adj C B := by
  simpa only [Adj, inter_comm] using h

def TwoStep (B C : Cut) : Prop := ∃ D : Cut, Adj B D ∧ Adj D C

/-- Exchange one selected site for one unselected site. -/
def exchange (B : Cut) (i j : Fin 11) (hi : i ∈ B.val) (hj : j ∉ B.val) : Cut :=
  ⟨insert j (B.val.erase i), by
    rw [card_insert_of_notMem (fun h => hj (mem_of_mem_erase h)),
      card_erase_of_mem hi, B.property]⟩

theorem exchange_eq_two_neighbors (B : Cut) (i j : Fin 11)
    (hi : i ∈ B.val) (hj : j ∉ B.val) :
    ∃ hj' : j ∈ (neighbor B i hi).val,
      exchange B i j hi hj = neighbor (neighbor B i hi) j hj' := by
  have hj' : j ∈ (neighbor B i hi).val := by simp [hj]
  refine ⟨hj', ?_⟩
  apply Subtype.ext
  ext k
  simp only [exchange, neighbor_val, mem_insert, mem_erase, mem_compl]
  tauto

theorem twoStep_exchange (B : Cut) (i j : Fin 11)
    (hi : i ∈ B.val) (hj : j ∉ B.val) : TwoStep B (exchange B i j hi hj) := by
  obtain ⟨hj', he⟩ := exchange_eq_two_neighbors B i j hi hj
  refine ⟨neighbor B i hi, adj_neighbor B i hi, ?_⟩
  rw [he]
  exact adj_neighbor _ _ _

/-- Every two physical cuts are connected by an even-length walk. -/
theorem even_connected (B C : Cut) : Relation.ReflTransGen TwoStep B C := by
  classical
  suffices h : ∀ n : ℕ, ∀ B : Cut, (B.val \ C.val).card = n →
      Relation.ReflTransGen TwoStep B C by
    exact h _ B rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B hcard
    by_cases hz : n = 0
    · have hsub : B.val ⊆ C.val := by
        apply sdiff_eq_empty_iff_subset.mp
        exact card_eq_zero.mp (hcard.trans hz)
      have he : B = C := Subtype.ext (eq_of_subset_of_card_le hsub (by rw [B.property, C.property]))
      subst B
      exact Relation.ReflTransGen.refl
    · have hn : (B.val \ C.val).Nonempty := card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hn
      obtain ⟨hiB, hiC⟩ := mem_sdiff.mp hi
      have hother : (C.val \ B.val).Nonempty := by
        by_contra hemp
        have hsub : C.val ⊆ B.val := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hemp)
        have he : C.val = B.val := eq_of_subset_of_card_le hsub (by rw [B.property, C.property])
        exact hiC (he.symm ▸ hiB)
      obtain ⟨j, hj⟩ := hother
      obtain ⟨hjC, hjB⟩ := mem_sdiff.mp hj
      let D := exchange B i j hiB hjB
      have hdiff : D.val \ C.val = (B.val \ C.val).erase i := by
        ext k
        simp only [D, exchange, mem_sdiff, mem_insert, mem_erase]
        by_cases hkj : k = j
        · subst k
          simp [hjC]
        · tauto
      have hsmall : (D.val \ C.val).card < n := by
        rw [hdiff, card_erase_of_mem hi, hcard]
        omega
      have hDC := ih _ hsmall D rfl
      exact (Relation.ReflTransGen.single (twoStep_exchange B i j hiB hjB)).trans hDC

theorem connected (B C : Cut) : Relation.ReflTransGen Adj B C := by
  have h := even_connected B C
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail D E h hDE ih =>
    obtain ⟨F, hDF, hFE⟩ := hDE
    exact (ih.tail hDF).tail hFE

/-- An edge rule that applies an involution forces all vertex values to be
equal: every pair is related by an even number of edge applications. -/
theorem constant_of_adj_involution {A : Type*} (f : Cut → A) (T : A → A)
    (hT : Function.Involutive T) (hf : ∀ B C, Adj B C → f C = T (f B))
    (B C : Cut) : f B = f C := by
  have h := even_connected B C
  induction h with
  | refl => rfl
  | @tail D E h hDE ih =>
    obtain ⟨F, hDF, hFE⟩ := hDE
    rw [hf F E hFE, hf D F hDF, hT]
    exact ih

/-- The common vertex value is fixed by the edge involution. -/
theorem fixed_of_adj_involution {A : Type*} (f : Cut → A) (T : A → A)
    (hT : Function.Involutive T) (hf : ∀ B C, Adj B C → f C = T (f B))
    (B : Cut) : T (f B) = f B := by
  have hn : B.val.Nonempty := card_pos.mp (by rw [B.property]; decide)
  obtain ⟨i, hi⟩ := hn
  have hc := constant_of_adj_involution f T hT hf B (neighbor B i hi)
  rw [hf B _ (adj_neighbor B i hi)] at hc
  exact hc.symm

end AME113Results.SixSiteCuts
