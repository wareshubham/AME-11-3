import AME113Results.PauliSupportCount
import AME113Results.PauliCoordinateRank

namespace AME113Results.PauliShortening

open Finset ParentWeylSupport FourierRobustDensity
open scoped BigOperators

noncomputable section
variable {n : ℕ}

theorem support_count_zero_of_rank_zero (L : Submodule Trit (PauliLabel n))
    (S : Finset (Fin n)) (hr : Module.finrank Trit (shortened L S) = 0) :
    (weightSixSupports L S).card = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro B hB
  obtain ⟨hBS,hcard,u,hu,hsupp⟩ := (mem_weightSixSupports L S B).mp hB
  have humem : u ∈ shortened L S :=
    ⟨hu,(support_subset_iff u S).mp (by rw [hsupp]; exact hBS)⟩
  rw [Submodule.finrank_eq_zero.mp hr] at humem
  have hz : u = 0 := humem
  rw [hz,labelSupport_zero] at hsupp
  rw [← hsupp] at hcard
  simp at hcard

theorem support_count_erase_inactive (L : Submodule Trit (PauliLabel n))
    (S : Finset (Fin n)) (i : Fin n) (hi : coordinateRank (shortened L S) i = 0) :
    weightSixSupports L (S.erase i) = weightSixSupports L S := by
  classical
  rw [weightSixSupports_erase]
  apply filter_eq_self.mpr
  intro B hB
  obtain ⟨hBS,_,u,hu,hsupp⟩ := (mem_weightSixSupports L S B).mp hB
  have humem : u ∈ shortened L S :=
    ⟨hu,(support_subset_iff u S).mp (by rw [hsupp]; exact hBS)⟩
  have hz := (coordinateRank_eq_zero_iff _ i).mp hi u humem
  rw [← hsupp]
  simp [labelSupport,hz]

theorem support_count_rank_one_active (L : Submodule Trit (PauliLabel n))
    (S : Finset (Fin n)) (hS : 6 < S.card)
    (hr : Module.finrank Trit (shortened L S) = 1)
    (hactive : ∀ i ∈ S, 0 < coordinateRank (shortened L S) i) :
    (weightSixSupports L S).card = 0 := by
  have he := support_count_double_count L S
  have hz (i : Fin n) (hi : i ∈ S) : (weightSixSupports L (S.erase i)).card = 0 := by
    apply support_count_zero_of_rank_zero
    have hrank := rank_erase L S i
    have hp := hactive i hi
    omega
  rw [sum_eq_zero hz] at he
  have hpos : 0 < S.card - 6 := by omega
  nlinarith

end
end AME113Results.PauliShortening
