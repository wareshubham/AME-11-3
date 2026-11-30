import AME113Results.PauliRankOneCap

namespace AME113Results.PauliShortening

open Finset FourierRobustDensity
open scoped BigOperators

noncomputable section
variable {n : ℕ}

theorem actual_admissibleOnes {L : Submodule Trit (PauliLabel n)} (hL : RankCapped L)
    (S : Finset (Fin n))
    (hactive : ∀ i ∈ S, 0 < coordinateRank (shortened L S) i) :
    admissibleOnes S.card (Module.finrank Trit (shortened L S)) (rankOneCoordinates L S).card := by
  classical
  let R := rankOneCoordinates L S
  have hRS : R ⊆ S := filter_subset _ _
  have hR (i : Fin n) (hi : i ∈ R) : coordinateRank (shortened L S) i = 1 :=
    (mem_filter.mp hi).2
  refine ⟨card_le_card hRS,?_,rank_one_mds_cap hL S,?_,?_⟩
  · intro j hj
    have hjle : j ≤ R.card := by
      change j ≤ (rankOneCoordinates L S).card
      have ht := mem_range.mp hj
      omega
    obtain ⟨J,hJR,hJcard⟩ := exists_subset_card_eq hjle
    have hdrop := rank_drop_le_card L S J (fun i hi => (hR i (hJR hi)).le)
    have hc := hL (S \ J)
    rw [card_sdiff_of_subset (hJR.trans hRS),hJcard] at hc
    rw [hJcard] at hdrop
    exact hdrop.trans (Nat.add_le_add_left hc j)
  · by_cases hz : R.card = 0
    · exact Or.inl hz
    · right
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
      have he := rank_erase L S i
      rw [hR i hi] at he
      have hc := hL (S.erase i)
      rw [card_erase_of_mem (hRS hi)] at hc
      omega
  · by_cases heq : R.card = S.card
    · exact Or.inl heq
    · right
      have hex : ∃ i ∈ S, i ∉ R := by
        by_contra h
        push Not at h
        exact heq (card_le_card hRS |>.antisymm (card_le_card h))
      obtain ⟨i,hi,hin⟩ := hex
      have hone : coordinateRank (shortened L S) i ≠ 1 := by
        intro he
        exact hin (mem_filter.mpr ⟨hi,he⟩)
      have ht : coordinateRank (shortened L S) i = 2 := by
        have hpos := hactive i hi
        have hle := coordinateRank_le_two (shortened L S) i
        omega
      have he := rank_erase L S i
      rw [ht] at he
      have hc := hL (S.erase i)
      rw [card_erase_of_mem hi] at hc
      omega

end
end AME113Results.PauliShortening
