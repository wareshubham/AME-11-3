import AME113Results.PauliShortening

/-! Weight-six support counts of actual shortened ternary label spaces. -/

namespace AME113Results.PauliShortening

open Finset ParentWeylSupport FourierRobustDensity
open scoped BigOperators

noncomputable section
variable {n : ℕ}

def weightSixSupports (L : Submodule Trit (PauliLabel n)) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical
  exact (S.powersetCard 6).filter fun B => ∃ u ∈ L, labelSupport u = B

@[simp] theorem mem_weightSixSupports (L : Submodule Trit (PauliLabel n))
    (S B : Finset (Fin n)) : B ∈ weightSixSupports L S ↔
      B ⊆ S ∧ B.card = 6 ∧ ∃ u ∈ L, labelSupport u = B := by
  classical
  simp [weightSixSupports, mem_powersetCard, and_assoc]

theorem weightSixSupports_card_le_choose (L : Submodule Trit (PauliLabel n))
    (S : Finset (Fin n)) : (weightSixSupports L S).card ≤ S.card.choose 6 := by
  classical
  exact (card_filter_le _ _).trans_eq (card_powersetCard _ _)

@[simp] theorem labelSupport_zero : labelSupport (0 : PauliLabel n) = ∅ := by
  simp [labelSupport]

@[simp] theorem labelSupport_neg (u : PauliLabel n) : labelSupport (-u) = labelSupport u := by
  classical
  ext i
  simp [labelSupport]

theorem label_ne_neg_of_ne_zero {u : PauliLabel n} (hu : u ≠ 0) : u ≠ -u := by
  intro h
  have htwo : (2 : Trit) • u = 0 := by
    calc
      (2 : Trit) • u = u+u := by rw [show (2 : Trit) = 1+1 by decide, add_smul, one_smul]
      _ = u + -u := congrArg (u + ·) h
      _ = 0 := add_neg_cancel u
  exact hu ((smul_eq_zero.mp htwo).resolve_left (by decide))

theorem weightSixSupports_projective_bound (L : Submodule Trit (PauliLabel n))
    (S : Finset (Fin n)) :
    (weightSixSupports L S).card ≤ (3 ^ Module.finrank Trit (shortened L S) - 1) / 2 := by
  classical
  let K := shortened L S
  let words : Finset K := univ.erase 0
  have hfiber (B : Finset (Fin n)) (hB : B ∈ weightSixSupports L S) :
      2 ≤ (words.filter fun u => labelSupport u.val = B).card := by
    obtain ⟨hBS,hcard,u,hu,hsupp⟩ := (mem_weightSixSupports L S B).mp hB
    have huz : u ≠ 0 := by
      intro hz
      rw [hz,labelSupport_zero] at hsupp
      rw [← hsupp] at hcard
      simp at hcard
    let w : K := ⟨u,hu,(support_subset_iff u S).mp (by rw [hsupp]; exact hBS)⟩
    have hw : w ≠ 0 := fun h => huz (congrArg Subtype.val h)
    have hne : w ≠ -w := fun h => label_ne_neg_of_ne_zero huz (congrArg Subtype.val h)
    have hsub : ({w,-w} : Finset K) ⊆ words.filter (fun u => labelSupport u.val = B) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp [words,hw,w,hsupp]
      · simp [words,hw,w,hsupp]
    have hc := card_le_card hsub
    simpa [hne] using hc
  have hsum := sum_le_sum (s := weightSixSupports L S) hfiber
  rw [sum_card_fiberwise_eq_card_filter] at hsum
  have htotal := hsum.trans (card_filter_le words _)
  have hwords : words.card = 3 ^ Module.finrank Trit K - 1 := by
    change (univ.erase (0 : K)).card = _
    rw [card_erase_of_mem (mem_univ (0 : K)), card_univ, Module.card_eq_pow_finrank (K := Trit), ZMod.card]
  rw [hwords] at htotal
  simp only [sum_const, nsmul_eq_mul] at htotal
  exact (Nat.le_div_iff_mul_le (by decide)).mpr htotal

theorem weightSixSupports_erase (L : Submodule Trit (PauliLabel n))
    (S : Finset (Fin n)) (i : Fin n) :
    weightSixSupports L (S.erase i) = (weightSixSupports L S).filter fun B => i ∉ B := by
  classical
  ext B
  simp [mem_weightSixSupports, subset_erase, and_assoc, and_left_comm, and_comm]

theorem support_count_double_count (L : Submodule Trit (PauliLabel n))
    (S : Finset (Fin n)) :
    ∑ i ∈ S, (weightSixSupports L (S.erase i)).card =
      (S.card-6) * (weightSixSupports L S).card := by
  classical
  have hterm (B : Finset (Fin n)) (hB : B ∈ weightSixSupports L S) :
      (∑ i ∈ S, if i ∉ B then 1 else 0) = S.card - 6 := by
    obtain ⟨hBS,hcard,_⟩ := (mem_weightSixSupports L S B).mp hB
    rw [← card_filter]
    have he : S.filter (fun i => i ∉ B) = S \ B := by ext i; simp
    rw [he,card_sdiff_of_subset hBS,hcard]
  calc
    (∑ i ∈ S, (weightSixSupports L (S.erase i)).card) =
        ∑ i ∈ S, ∑ B ∈ weightSixSupports L S, if i ∉ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [weightSixSupports_erase,card_eq_sum_ones,sum_filter]
    _ = ∑ B ∈ weightSixSupports L S, ∑ i ∈ S, if i ∉ B then (1 : ℕ) else 0 := sum_comm
    _ = ∑ B ∈ weightSixSupports L S, (S.card-6) := sum_congr rfl hterm
    _ = (S.card-6) * (weightSixSupports L S).card := by simp [Nat.mul_comm]

end
end AME113Results.PauliShortening
