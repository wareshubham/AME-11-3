import AME113Results.ParentPositiveGap
import Mathlib.Data.Finset.Powerset

/-! Joint-measurement miss constraints for an eleven-site probability law. -/

namespace AME113Results.ParentClassicalMisses

open Finset
open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

abbrev Sites := Finset (Fin 11)

def hitProbability (p : Ω → ℝ) (miss : Ω → Sites) (S : Sites) : ℝ :=
  ∑ x, if Disjoint S (miss x) then p x else 0

def missProbability (p : Ω → ℝ) (miss : Ω → Sites) (i : Fin 11) : ℝ :=
  ∑ x, if i ∈ miss x then p x else 0

theorem missProbability_nonneg (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (miss : Ω → Sites) (i : Fin 11) : 0 ≤ missProbability p miss i := by
  apply sum_nonneg
  intro x _
  split_ifs
  · exact hp x
  · exact le_rfl

theorem union_bound (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hmass : ∑ x, p x = 1)
    (miss : Ω → Sites) (S : Sites) :
    1 - hitProbability p miss S ≤ ∑ i ∈ S, missProbability p miss i := by
  classical
  have hpoint (x : Ω) : (if Disjoint S (miss x) then (0 : ℝ) else 1) ≤
      ∑ i ∈ S, if i ∈ miss x then (1 : ℝ) else 0 := by
    by_cases hd : Disjoint S (miss x)
    · rw [if_pos hd]
      exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [if_neg hd]
      have hex : ∃ i, i ∈ S ∧ i ∈ miss x := by
        by_contra h
        push Not at h
        exact hd (disjoint_left.mpr fun i hi hm => h i hi hm)
      obtain ⟨i,hi,hm⟩ := hex
      have h := single_le_sum (s := S) (f := fun i => if i ∈ miss x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hi
      simpa only [if_pos hm] using h
  have h := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hpoint x) (hp x)
  have hleft : (∑ x, p x * (if Disjoint S (miss x) then (0 : ℝ) else 1)) =
      1-hitProbability p miss S := by
    calc
      _ = ∑ x, (p x - if Disjoint S (miss x) then p x else 0) := by
        apply sum_congr rfl
        intro x _
        split_ifs <;> ring
      _ = _ := by rw [sum_sub_distrib, hmass]; rfl
  have hright : (∑ x, p x * ∑ i ∈ S, if i ∈ miss x then (1 : ℝ) else 0) =
      ∑ i ∈ S, missProbability p miss i := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp only [missProbability, mul_ite, mul_one, mul_zero]
  rwa [hleft, hright] at h

theorem sum_missProbability (p : Ω → ℝ) (miss : Ω → Sites) :
    (∑ i : Fin 11, missProbability p miss i) = ∑ x, p x * (miss x).card := by
  classical
  unfold missProbability
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [mul_comm]

theorem sum_five_hitProbability (p : Ω → ℝ) (miss : Ω → Sites) :
    (∑ S ∈ (univ : Sites).powersetCard 5, hitProbability p miss S) =
      ∑ x, p x * ((11-(miss x).card).choose 5 : ℝ) := by
  classical
  unfold hitProbability
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hset : ((univ : Sites).powersetCard 5).filter (fun S => Disjoint S (miss x)) =
      (miss x)ᶜ.powersetCard 5 := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hc,hd⟩
      refine ⟨?_,hc⟩
      intro i hi
      exact mem_compl.mpr (fun hm => disjoint_left.mp hd hi hm)
    · rintro ⟨hs,hc⟩
      refine ⟨hc,disjoint_left.mpr ?_⟩
      intro i hi hm
      exact mem_compl.mp (hs hi) hm
  simp only [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
    hset, card_powersetCard, card_compl, Fintype.card_fin]
  ring

theorem average_five_hit_bound (p : Ω → ℝ) (miss : Ω → Sites)
    (hhit : ∀ S : Sites, S.card = 5 → hitProbability p miss S ≤ (1/7 : ℝ)) :
    (∑ x, p x * (((11-(miss x).card).choose 5 : ℝ)/462)) ≤ (1/7 : ℝ) := by
  have h := sum_le_sum (s := (univ : Sites).powersetCard 5)
    (fun S hS => hhit S (mem_powersetCard.mp hS).2)
  rw [sum_five_hitProbability] at h
  norm_num [card_powersetCard, Nat.choose] at h
  have he : (∑ x, p x * (((11-(miss x).card).choose 5 : ℝ)/462)) =
      (∑ x, p x * ((11-(miss x).card).choose 5 : ℝ))/462 := by
    rw [sum_div]
    apply sum_congr rfl
    intro x _
    ring
  rw [he]
  linarith

/-- All-hit bounds on the five-site tests force the two miss constraints
used by the strict impurity optimization. -/
theorem miss_constraints (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hmass : ∑ x, p x = 1)
    (miss : Ω → Sites)
    (hhit : ∀ S : Sites, S.card = 5 → hitProbability p miss S ≤ (1/7 : ℝ)) :
    (∀ S : Sites, S.card = 5 → (6/7 : ℝ) ≤ ∑ i ∈ S, missProbability p miss i) ∧
      (20/7 : ℝ) ≤ ∑ i : Fin 11, missProbability p miss i := by
  refine ⟨?_,?_⟩
  · intro S hS
    have h := union_bound p hp hmass miss S
    linarith [hhit S hS]
  · have ha := average_five_hit_bound p miss hhit
    have hpoint (x : Ω) : ((19 : ℝ)-5*(miss x).card)/33 ≤
        ((11-(miss x).card).choose 5 : ℝ)/462 := by
      have hc : (miss x).card < 12 := by
        have h := card_le_card (subset_univ (miss x))
        simp only [card_univ, Fintype.card_fin] at h
        omega
      exact ParentPositiveGap.five_hit_affine_lower ⟨(miss x).card,hc⟩
    have h := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (hpoint x) (hp x)
    have he : (∑ x, p x * (((19 : ℝ)-5*(miss x).card)/33)) =
        19/33-(5/33)*∑ x, p x*(miss x).card := by
      calc
        _ = ∑ x, ((19/33 : ℝ)*p x - (5/33)*(p x*(miss x).card)) := by
          apply sum_congr rfl
          intro x _
          ring
        _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hmass]; ring
    rw [he] at h
    rw [sum_missProbability]
    linarith

end

end AME113Results.ParentClassicalMisses
