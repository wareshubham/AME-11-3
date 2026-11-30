import AME113Results.PauliAdmissibleOnes
import AME113Results.PauliSupportBasic

/-! The shortening recurrence applies to the support counts of an actual
ternary subspace satisfying the physical shortened-rank caps. -/

namespace AME113Results.PauliShortening

open Finset FourierRobustDensity
open scoped BigOperators

noncomputable section
variable {n : ℕ}

theorem full_support_count_step {L : Submodule Trit (PauliLabel n)} (hL : RankCapped L)
    (S : Finset (Fin n)) (hS : 6 < S.card)
    (hactive : ∀ i ∈ S, 0 < coordinateRank (shortened L S) i)
    (previous : ℕ → ℕ)
    (hprev : ∀ i ∈ S, (weightSixSupports L (S.erase i)).card ≤
      previous (Module.finrank Trit (shortened L (S.erase i)))) :
    (weightSixSupports L S).card ≤
      if Module.finrank Trit (shortened L S) = 1 then 0 else
      ((range (S.card+1)).filter (admissibleOnes S.card (Module.finrank Trit (shortened L S)))).sup
        fun m => (m * previous (Module.finrank Trit (shortened L S)-1) +
          (S.card-m) * previous (Module.finrank Trit (shortened L S)-2)) / (S.card-6) := by
  classical
  let r := Module.finrank Trit (shortened L S)
  let R := rankOneCoordinates L S
  by_cases hr : r = 1
  · rw [if_pos hr,support_count_rank_one_active L S hS hr hactive]
  · rw [if_neg hr]
    have hRcard : R.card ≤ S.card := card_le_card (filter_subset _ _)
    have hm : R.card ∈ (range (S.card+1)).filter (admissibleOnes S.card r) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),actual_admissibleOnes hL S hactive⟩
    apply le_trans _ (le_sup hm)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < S.card-6)).mpr
    have hsum := sum_le_sum (s := S) (fun i hi => show
      (weightSixSupports L (S.erase i)).card ≤
        if coordinateRank (shortened L S) i = 1 then previous (r-1) else previous (r-2) from by
      have he := rank_erase L S i
      have hp := hprev i hi
      by_cases hone : coordinateRank (shortened L S) i = 1
      · rw [if_pos hone]
        have herase : Module.finrank Trit (shortened L (S.erase i)) = r-1 := by
          dsimp [r]; omega
        exact herase ▸ hp
      · rw [if_neg hone]
        have hpos := hactive i hi
        have htwo := coordinateRank_le_two (shortened L S) i
        have herase : Module.finrank Trit (shortened L (S.erase i)) = r-2 := by
          dsimp [r]; omega
        exact herase ▸ hp)
    rw [support_count_double_count] at hsum
    have hnot : (S.filter fun i => ¬coordinateRank (shortened L S) i = 1).card = S.card-R.card := by
      have hc := card_filter_add_card_filter_not (s := S) (fun i => coordinateRank (shortened L S) i = 1)
      change R.card + _ = _ at hc
      omega
    rw [sum_ite,sum_const,sum_const] at hsum
    simp only [nsmul_eq_mul] at hsum
    rw [hnot] at hsum
    simpa [R,rankOneCoordinates,r,Nat.mul_comm] using hsum

theorem actual_shortening_bound {L : Submodule Trit (PauliLabel n)} (hL : RankCapped L)
    (S : Finset (Fin n)) :
    (weightSixSupports L S).card ≤ shorteningCap S.card (Module.finrank Trit (shortened L S)) := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  let r := Module.finrank Trit (shortened L S)
  have hrank := hL S
  have hchoose := weightSixSupports_card_le_choose L S
  have hproj := weightSixSupports_projective_bound L S
  cases hn : S.card with
  | zero =>
    have hz : Module.finrank Trit (shortened L S) = 0 := by
      have hS : S = ∅ := card_eq_zero.mp hn
      simp [hS]
    rw [support_count_zero_of_rank_zero L S hz,shorteningCap]
  | succ k =>
    rw [shorteningCap]
    unfold shorteningStep
    by_cases hz : r = 0
    · rw [if_pos (Or.inl hz),support_count_zero_of_rank_zero L S hz]
    · have hnot : ¬(r = 0 ∨ rankCap (k+1) < r) := by rw [hn] at hrank; omega
      rw [if_neg hnot]
      by_cases hsmall : k+1 ≤ 6
      · rw [if_pos hsmall]
        exact le_min (hn ▸ hchoose) hproj
      · rw [if_neg hsmall]
        apply le_min (hn ▸ hchoose)
        apply le_min hproj
        by_cases hinactive : ∃ i ∈ S, coordinateRank (shortened L S) i = 0
        · obtain ⟨i,hi,hzero⟩ := hinactive
          have he := rank_erase L S i
          rw [hzero,zero_add] at he
          have hcard : (S.erase i).card = k := by rw [card_erase_of_mem hi,hn]; omega
          have hprev := ih (S.erase i) (erase_ssubset hi)
          rw [hcard,he,support_count_erase_inactive L S i hzero] at hprev
          have hcap := hL (S.erase i)
          rw [he,hcard] at hcap
          apply le_trans hprev
          apply le_max_of_le_left
          have hk : k+1-1 = k := by omega
          rw [hk,if_pos hcap]
        · have hactive : ∀ i ∈ S, 0 < coordinateRank (shortened L S) i := by
            intro i hi
            exact Nat.pos_of_ne_zero (fun hz => hinactive ⟨i,hi,hz⟩)
          have hstep := full_support_count_step hL S (by omega) hactive (shorteningCap k) (by
            intro i hi
            have hp := ih (S.erase i) (erase_ssubset hi)
            have hcard : (S.erase i).card = k := by rw [card_erase_of_mem hi,hn]; omega
            simpa only [hcard] using hp)
          apply le_trans hstep
          apply le_max_of_le_right
          simp only [hn]
          exact le_rfl

theorem actual_eleven_support_bound {L : Submodule Trit (PauliLabel 11)} (hL : RankCapped L) :
    (weightSixSupports L univ).card ≤ 159 := by
  have h := actual_shortening_bound hL univ
  have hr : Module.finrank Trit L ≤ 8 := by
    have hc := hL univ
    rw [shortened_univ L] at hc
    simpa [rankCap] using hc
  let r : Fin 9 := ⟨Module.finrank Trit L,by omega⟩
  rw [shortened_univ L] at h
  simp only [card_univ,Fintype.card_fin] at h
  rw [eleven_shortening_table r] at h
  have ht : ∀ i : Fin 9, (#[0,1,4,12,30,66,87,114,159] : Array ℕ)[i.val]! ≤ 159 := by
    decide +kernel
  exact h.trans (ht r)

end
end AME113Results.PauliShortening
