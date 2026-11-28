import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-! The finite obstruction used for three overlapping diagonal reductions. -/

namespace AME113Results

open Finset

/-- Nine rows on five ternary coordinates cannot have every pair uniform.
After fixing a row, each coordinate has two further matching rows, and
the five sets of further matches must be disjoint. -/
theorem no_pairwise_uniform_nine_rows (rows : Fin 9 → Fin 5 → Fin 3)
    (hpairs : ∀ i j : Fin 5, i ≠ j → ∀ a b : Fin 3,
      (univ.filter fun r => rows r i = a ∧ rows r j = b).card = 1) : False := by
  classical
  let s : Fin 5 → Finset (Fin 9) := fun i => (univ.filter fun r => rows r i = rows 0 i).erase 0
  have hs (i : Fin 5) : (s i).card = 2 := by
    let j := i + 1
    have hne : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = (i.val+1)%5 at hv
      omega
    let v : Finset (Fin 9) := univ.filter fun r => rows r i = rows 0 i
    have hcard : v.card = 3 := by
      rw [card_eq_sum_card_fiberwise
        (f := fun r : Fin 9 => rows r j) (t := (univ : Finset (Fin 3))) (fun _ _ => mem_univ _)]
      have hf (b : Fin 3) : (v.filter fun r => rows r j = b).card = 1 := by
        simpa [v, filter_filter, and_comm] using hpairs i j hne (rows 0 i) b
      simp [hf, Fintype.card_fin]
    change (v.erase 0).card = 2
    rw [card_erase_of_mem (by simp [v]), hcard]
  have hdisj : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint s := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro r hri hrj
    have hne : r ≠ 0 := (mem_erase.mp hri).1
    have hri' : rows r i = rows 0 i := (mem_filter.mp (mem_erase.mp hri).2).2
    have hrj' : rows r j = rows 0 j := (mem_filter.mp (mem_erase.mp hrj).2).2
    let v : Finset (Fin 9) := univ.filter fun z => rows z i = rows 0 i ∧ rows z j = rows 0 j
    have hv : v.card = 1 := hpairs i j hij (rows 0 i) (rows 0 j)
    have htwo : 1 < v.card := one_lt_card.mpr
      ⟨r, by simp [v, hri', hrj'], 0, by simp [v], hne⟩
    omega
  have hlarge : ((univ : Finset (Fin 5)).biUnion s).card = 10 := by
    rw [card_biUnion hdisj]
    simp [hs, Fintype.card_fin]
  have hsub : (univ : Finset (Fin 5)).biUnion s ⊆ (univ : Finset (Fin 9)).erase 0 := by
    intro r hr
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hr
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1, mem_univ _⟩
  have hsmall := card_le_card hsub
  rw [hlarge, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin] at hsmall
  omega

end AME113Results
