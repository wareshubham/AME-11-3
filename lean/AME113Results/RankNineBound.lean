import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace AME113Results

open Finset

/-- The rational upper bound on a logical commuting subgroup at leakage ratio `ε`. -/
noncomputable def rankNineSubgroupBound (ε : ℝ) : ℝ := ε^2 + (7/16) * (1+6*ε)^2

/-- The final purity bound in the rank-nine argument. The ten small
directions and the individual dephasing bounds are explicit premises. -/
theorem rankNine_purity_contradiction (p : Fin 40 → ℝ) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/425) (htotal : ∑ v, p v = 4)
    (small : Finset (Fin 40)) (hcard : small.card = 10)
    (hs : ∀ v ∈ small, p v ≤ ε^2)
    (hp : ∀ v, 1 + 6 * p v ≤ 4 * rankNineSubgroupBound ε) : False := by
  classical
  let large := (univ : Finset (Fin 40)) \ small
  have hlarge : large.card = 30 := by
    rw [show large = (univ : Finset (Fin 40)) \ small from rfl,
      card_sdiff_of_subset (subset_univ _), hcard, card_univ, Fintype.card_fin]
  have hpart : ∑ v ∈ large, p v + ∑ v ∈ small, p v = 4 := by
    rw [sum_sdiff (subset_univ _), htotal]
  have hsmall : ∑ v ∈ small, p v ≤ 10 * ε^2 := by
    have h : (∑ v ∈ small, p v) ≤ ∑ _v ∈ small, ε^2 := sum_le_sum hs
    simpa [sum_const, hcard, nsmul_eq_mul] using h
  have hbig : ∑ v ∈ large, p v ≤ 30 * ((4 * rankNineSubgroupBound ε - 1)/6) := by
    have h : (∑ v ∈ large, p v) ≤ ∑ _v ∈ large, ((4 * rankNineSubgroupBound ε - 1)/6) :=
      sum_le_sum fun v _ => by linarith [hp v]
    simpa [sum_const, hlarge, nsmul_eq_mul] using h
  have hupper : (4 : ℝ) ≤ 15/4 + 105*ε + 345*ε^2 := by
    unfold rankNineSubgroupBound at hbig
    nlinarith
  have hsq : ε^2 ≤ (1/425 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hε) (show 0 ≤ (1/425 : ℝ) + ε by linarith)]
  nlinarith

end AME113Results
