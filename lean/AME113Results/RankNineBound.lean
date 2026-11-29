import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace AME113Results

open Finset

/-- The rational upper bound on a logical commuting subgroup at leakage ratio `ε`. -/
noncomputable def rankNineSubgroupBound (ε : ℝ) : ℝ := ε^2 + (7/16) * (1+6*ε)^2

/-- Sum the small-direction bounds and the pointwise bound from dephasing. -/
private theorem rankNine_total_le (p : Fin 40 → ℝ) (ε : ℝ)
    (htotal : ∑ v, p v = 4) (small : Finset (Fin 40))
    (hs : ∀ v ∈ small, p v ≤ ε^2)
    (hp : ∀ v, 1 + 6 * p v ≤ 4 * rankNineSubgroupBound ε) :
    (4 : ℝ) ≤ (small.card : ℝ)*ε^2 +
      ((40 - small.card : ℕ) : ℝ) * ((4 * rankNineSubgroupBound ε - 1)/6) := by
  classical
  let large := (univ : Finset (Fin 40)) \ small
  have hlarge : large.card = 40 - small.card := by
    rw [show large = (univ : Finset (Fin 40)) \ small from rfl,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hpart : ∑ v ∈ large, p v + ∑ v ∈ small, p v = 4 := by
    rw [sum_sdiff (subset_univ _), htotal]
  have hsmall : ∑ v ∈ small, p v ≤ (small.card : ℝ) * ε^2 := by
    have h : (∑ v ∈ small, p v) ≤ ∑ _v ∈ small, ε^2 := sum_le_sum hs
    simpa [sum_const, nsmul_eq_mul] using h
  have hbig : ∑ v ∈ large, p v ≤
      ((40 - small.card : ℕ) : ℝ) * ((4 * rankNineSubgroupBound ε - 1)/6) := by
    have h : (∑ v ∈ large, p v) ≤ ∑ _v ∈ large, ((4 * rankNineSubgroupBound ε - 1)/6) :=
      sum_le_sum fun v _ => by linarith [hp v]
    simpa [sum_const, hlarge, nsmul_eq_mul] using h
  calc
    (4 : ℝ) = (∑ v ∈ small, p v) + ∑ v ∈ large, p v := (add_comm _ _ |>.trans hpart).symm
    _ ≤ _ := add_le_add hsmall hbig

/-- The rank-nine purity contradiction from ten small directions. -/
theorem rankNine_purity_contradiction (p : Fin 40 → ℝ) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/425) (htotal : ∑ v, p v = 4)
    (small : Finset (Fin 40)) (hcard : small.card = 10)
    (hs : ∀ v ∈ small, p v ≤ ε^2)
    (hp : ∀ v, 1 + 6 * p v ≤ 4 * rankNineSubgroupBound ε) : False := by
  have hbound := rankNine_total_le p ε htotal small hs hp
  norm_num [hcard, rankNineSubgroupBound] at hbound
  have hupper : (4 : ℝ) ≤ 15/4 + 105*ε + 345*ε^2 := by
    nlinarith
  have hsq : ε^2 ≤ (1/425 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hε) (show 0 ≤ (1/425 : ℝ) + ε by linarith)]
  nlinarith

/-- Eleven small directions allow a larger leakage ratio in the rank-nine argument. -/
theorem rankNine_purity_contradiction_of_eleven (p : Fin 40 → ℝ) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/274) (htotal : ∑ v, p v = 4)
    (small : Finset (Fin 40)) (hcard : small.card = 11)
    (hs : ∀ v ∈ small, p v ≤ ε^2)
    (hp : ∀ v, 1 + 6 * p v ≤ 4 * rankNineSubgroupBound ε) : False := by
  have hbound := rankNine_total_le p ε htotal small hs hp
  norm_num [hcard, rankNineSubgroupBound] at hbound
  have hupper : (4 : ℝ) ≤ 29/8 + (203/2)*ε + (2009/6)*ε^2 := by
    nlinarith
  have hsq : ε^2 ≤ (1/274 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hε) (show 0 ≤ (1/274 : ℝ) + ε by linarith)]
  nlinarith

end AME113Results
