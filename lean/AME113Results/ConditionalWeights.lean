import AME113Results.Pauli
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace AME113Results

open Finset

/-- The size bound that follows from the pair inequality for a rank-three projector. -/
theorem six_le_support_of_pair_bound {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hlo : ∀ x, 0 ≤ q x) (hhi : ∀ x, q x ≤ 1) (hsum : ∑ x, q x = 3)
    (hpair : ∀ x y, x ≠ y → q x + q y ≤ 1) :
    6 ≤ (univ.filter fun x => 0 < q x).card := by
  classical
  let A := univ.filter fun x => 0 < q x
  have hA : ∑ x ∈ A, q x = 3 := by
    rw [← hsum]
    apply sum_subset (subset_univ _)
    intro x _ hx
    exact le_antisymm (le_of_not_gt fun hp => hx (mem_filter.mpr ⟨mem_univ _, hp⟩)) (hlo x)
  have h3 : 3 ≤ A.card := by
    have h : ∑ x ∈ A, q x ≤ ∑ _x ∈ A, (1 : ℝ) := sum_le_sum fun x _ => hhi x
    simpa [hA] using h
  have hpoint (x : ι) (hx : x ∈ A) :
      ((A.card : ℝ)-2) * q x + 3 ≤ (A.card : ℝ)-1 := by
    have h : (∑ y ∈ A.erase x, (q x + q y)) ≤ ∑ _y ∈ A.erase x, (1 : ℝ) :=
      sum_le_sum fun y hy => hpair x y (ne_of_mem_erase hy).symm
    have hsplit := sum_erase_add A q hx
    have hc : ((A.erase x).card : ℝ) = (A.card : ℝ)-1 := by
      rw [card_erase_of_mem hx, Nat.cast_sub (by omega)]
      norm_num
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
    rw [hc] at h
    rw [hA] at hsplit
    linarith
  have htotal : (∑ x ∈ A, (((A.card : ℝ)-2) * q x + 3)) ≤
      ∑ _x ∈ A, ((A.card : ℝ)-1) := sum_le_sum hpoint
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hA] at htotal
  by_contra hnot
  have h5 : A.card ≤ 5 := by
    change ¬ 6 ≤ A.card at hnot
    omega
  generalize hd : A.card = n at h3 h5 htotal
  interval_cases n <;> norm_num at htotal

/-- Three units of total mass with at most one third per coordinate need nine coordinates. -/
theorem nine_le_support_of_third_bound {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hlo : ∀ x, 0 ≤ q x) (hhi : ∀ x, q x ≤ 1/3) (hsum : ∑ x, q x = 3) :
    9 ≤ (univ.filter fun x => 0 < q x).card := by
  classical
  let A := univ.filter fun x => 0 < q x
  have hA : ∑ x ∈ A, q x = 3 := by
    rw [← hsum]
    apply sum_subset (subset_univ _)
    intro x _ hx
    exact le_antisymm (le_of_not_gt fun hp => hx (mem_filter.mpr ⟨mem_univ _, hp⟩)) (hlo x)
  have h : (∑ x ∈ A, q x) ≤ ∑ _x ∈ A, (1/3 : ℝ) := sum_le_sum fun x _ => hhi x
  simp only [hA, sum_const, nsmul_eq_mul] at h
  exact_mod_cast (show (9 : ℝ) ≤ (A.card : ℝ) by linarith)

/-- The weight-four shifts and weight-five diagonal observations cover every pair,
provided the given commuting code has minimum weight at least five. -/
theorem conditional_pair_weight_bound
    (hD : DanielsenDistanceBound) (L : Submodule Trit (PauliLabel 10))
    (hdim : Module.finrank Trit L = 10) (hL : IsIsotropic L)
    (h5 : ∀ u ∈ L, u ≠ 0 → 5 ≤ pauliWeight u)
    {ι : Type*} (q : ι → ℝ) (difference : ι → ι → PauliLabel 10)
    (hshift : ∀ x y, x ≠ y → ∀ W : PauliLabel 10,
      (∀ p ∈ L, commutation W p = commutation (difference x y) p) →
      pauliWeight W ≤ 4 → q x + q y ≤ 1)
    (hdiagonal : ∀ x y, x ≠ y → ∀ p ∈ L, pauliWeight p = 5 →
      commutation (difference x y) p = 0 → q x + q y ≤ 1) :
    ∀ x y, x ≠ y → q x + q y ≤ 1 := by
  intro x y hxy
  by_cases hex : ∃ W : PauliLabel 10,
    (∀ p ∈ L, commutation W p = commutation (difference x y) p) ∧ pauliWeight W ≤ 4
  · obtain ⟨W, hW, hw⟩ := hex
    exact hshift x y hxy W hW hw
  · have hmissing (W : PauliLabel 10)
        (hsyn : ∀ p ∈ L, commutation W p = commutation (difference x y) p) :
        5 ≤ pauliWeight W := by
      by_contra hn
      exact hex ⟨W, hsyn, by omega⟩
    obtain ⟨p, hp, hw, hcomm⟩ :=
      missing_syndrome_has_weight_five_annihilator hD L hdim hL h5 (difference x y) hmissing
    exact hdiagonal x y hxy p hp hw hcomm

end AME113Results
