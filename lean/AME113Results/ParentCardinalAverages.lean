import AME113Results.ParentPartialTrace
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Exact finite averaging over physical subsets of the eleven sites. -/

namespace AME113Results.ParentCardinalAverages

open Finset
open scoped BigOperators

noncomputable section

abbrev Sites := Finset (Fin 11)

def layerMean (f : Sites → ℝ) (k : ℕ) : ℝ :=
  (∑ S ∈ (univ : Sites).powersetCard k, f S) / ((11 : ℕ).choose k : ℝ)

theorem choose_ne_zero {k : ℕ} (hk : k ≤ 11) : ((11 : ℕ).choose k : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hk))

theorem layerMean_mul {k : ℕ} (hk : k ≤ 11) (f : Sites → ℝ) :
    ((11 : ℕ).choose k : ℝ) * layerMean f k =
      ∑ S ∈ (univ : Sites).powersetCard k, f S := by
  unfold layerMean
  field_simp [choose_ne_zero hk]

theorem layerMean_congr {k : ℕ} (f g : Sites → ℝ)
    (h : ∀ S, S.card = k → f S = g S) : layerMean f k = layerMean g k := by
  unfold layerMean
  congr 1
  apply sum_congr rfl
  intro S hS
  exact h S (mem_powersetCard.mp hS).2

theorem layerMean_const {k : ℕ} (hk : k ≤ 11) (c : ℝ) :
    layerMean (fun _ => c) k = c := by
  unfold layerMean
  simp only [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ c (choose_ne_zero hk)

theorem layerMean_smul (c : ℝ) (f : Sites → ℝ) (k : ℕ) :
    layerMean (fun S => c * f S) k = c * layerMean f k := by
  unfold layerMean
  rw [← mul_sum]
  ring

theorem layerMean_sub (f g : Sites → ℝ) (k : ℕ) :
    layerMean (fun S => f S - g S) k = layerMean f k - layerMean g k := by
  unfold layerMean
  rw [sum_sub_distrib, sub_div]

theorem sum_by_card (w : ℕ → ℝ) (f : Sites → ℝ) :
    (∑ S : Sites, w S.card * f S) =
      ∑ t : Fin 12, w t.val * ∑ S ∈ (univ : Sites).powersetCard t.val, f S := by
  have hu : (univ : Finset Sites) = (univ : Sites).powerset := by ext S; simp
  rw [hu, sum_powerset, card_univ, Fintype.card_fin]
  change (∑ t ∈ range 12, ∑ S ∈ (univ : Sites).powersetCard t, w S.card * f S) = _
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [(mem_powersetCard.mp hS).2]

theorem weighted_mean_sum (w : ℕ → ℝ) (f : Sites → ℝ) :
    (∑ S : Sites, w S.card * f S) =
      ∑ t : Fin 12, w t.val * ((11 : ℕ).choose t.val : ℝ) * layerMean f t.val := by
  rw [sum_by_card]
  apply sum_congr rfl
  intro t _
  rw [mul_assoc, layerMean_mul (by omega : t.val ≤ 11)]

theorem layerMean_compl {k : ℕ} (hk : k ≤ 11) (f : Sites → ℝ)
    (hcomp : ∀ S, f Sᶜ = f S) : layerMean f (11-k) = layerMean f k := by
  unfold layerMean
  rw [Nat.choose_symm hk]
  congr 1
  refine sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
  · intro S hS
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _, ?_⟩
    rw [card_compl, (mem_powersetCard.mp hS).2]
    simp only [Fintype.card_fin]
    omega
  · intro S _ T _ h
    simpa using congrArg (fun U : Sites => Uᶜ) h
  · intro T hT
    refine ⟨Tᶜ, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, compl_compl T⟩
    rw [card_compl, (mem_powersetCard.mp hT).2]
    simp
  · intro S _
    exact (hcomp S).symm

theorem sum_supersets (k : ℕ) (S : Sites) :
    (((univ : Sites).powersetCard k).filter (S ⊆ ·)).card =
      if S.card ≤ k then (11-S.card).choose (k-S.card) else 0 := by
  by_cases h : S.card ≤ k
  · rw [if_pos h, card_filter_powersetCard_subset S univ k (subset_univ S) h]
    simp
  · rw [if_neg h, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    have ht := mem_filter.mp hT
    have hc := card_le_card ht.2
    rw [(mem_powersetCard.mp ht.1).2] at hc
    exact h hc

theorem sum_powersets_in_layer (k : ℕ) (f : Sites → ℝ) :
    (∑ T ∈ (univ : Sites).powersetCard k, ∑ S ∈ T.powerset, f S) =
      ∑ S : Sites, (if S.card ≤ k then ((11-S.card).choose (k-S.card) : ℝ) else 0) * f S := by
  have hs (T : Sites) : T.powerset = (univ : Finset Sites).filter (· ⊆ T) := by
    ext S
    simp
  simp_rw [hs, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_supersets]
  split_ifs <;> simp_all

end

end AME113Results.ParentCardinalAverages
