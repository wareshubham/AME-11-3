import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# The strict eleven-site sector-impurity bound

This file verifies the complete real-variable optimization in
`proofs/parent-positive-gap.md`, including the strict equality obstruction.
The variables are miss probabilities and lower bounds for local impurities.
The quantum ground-sector decomposition, its flat five-site marginals, the
rank-six shadow argument, and the Weyl trial identities are analytic inputs;
this file does not assert that those constructions have been formalized.
-/

namespace AME113Results.ParentPositiveGap

open Finset

/-- The pointwise five-set hit estimate, including all twelve possible miss counts. -/
theorem five_hit_affine_lower (k : Fin 12) :
    ((19 : ℝ) - 5 * k.val) / 33 ≤ ((11 - k.val).choose 5 : ℝ) / 462 := by
  fin_cases k <;> norm_num [Nat.choose]

/-- An upper bound of one seventh for the average five-set hit probability
forces at least `20/7` expected misses. -/
theorem expected_misses_lower (p : Fin 12 → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hmass : ∑ k, p k = 1)
    (hhit : ∑ k, p k * (((11 - k.val).choose 5 : ℝ) / 462) ≤ 1 / 7) :
    20 / 7 ≤ ∑ k, p k * k.val := by
  have h := sum_le_sum (s := univ) fun k _ =>
    mul_le_mul_of_nonneg_left (five_hit_affine_lower k) (hp k)
  have hlin : (∑ k, p k * (((19 : ℝ) - 5 * k.val) / 33)) =
      19 / 33 - (5 / 33) * ∑ k, p k * k.val := by
    calc
      _ = ∑ k, ((19 / 33 : ℝ) * p k - (5 / 33) * (p k * k.val)) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hmass]; ring
  rw [hlin] at h
  linarith

/-- The chord used for the seven rates at or above the fifth rate. -/
theorem impurity_chord {q u s : ℝ} (hs : 0 ≤ s) (hsq : s ≤ q)
    (hlinear : q ≤ u) (hquad : 2 * q * (1 - q) ≤ u) :
    (1 - 2 * s) * q + s ≤ u := by
  by_cases hq : q ≤ 1 / 2
  · have hprod := mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hq)
    nlinarith
  · have hprod := mul_nonneg hs (show 0 ≤ 2 * q - 1 by linarith)
    nlinarith

/-- All eleven-site feasible rate profiles have strictly more than `922/245`
total impurity.  The four lower rates are `a`, the seven remaining rates are
`b`, and `s` is the separating fifth rate.  The theorem proves strictness;
it does not take a strict impurity estimate as a hypothesis. -/
theorem strict_impurity_bound
    (a I : Fin 4 → ℝ) (b J : Fin 7 → ℝ) (s : ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (has : ∀ i, a i ≤ s) (hsb : ∀ i, s ≤ b i)
    (hfirst : 6 / 7 ≤ (∑ i, a i) + s)
    (htotal : 20 / 7 ≤ (∑ i, a i) + ∑ i, b i)
    (hIlinear : ∀ i, a i ≤ I i) (hIquad : ∀ i, 2 * a i * (1 - a i) ≤ I i)
    (hJlinear : ∀ i, b i ≤ J i) (hJquad : ∀ i, 2 * b i * (1 - b i) ≤ J i) :
    922 / 245 < (∑ i, I i) + ∑ i, J i := by
  classical
  have ha_sum : (∑ i, a i) ≤ 4 * s := by
    have h := sum_le_sum (s := univ) fun i _ => has i
    simpa using h
  have hslo : 6 / 35 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  by_cases hs : s ≤ 1 / 2
  · have hApoint (i : Fin 4) : 2 * (1 - s) * a i ≤ I i := by
      have hprod := mul_nonneg (ha0 i) (sub_nonneg.mpr (has i))
      nlinarith [hIquad i]
    have hBpoint (i : Fin 7) : (1 - 2 * s) * b i + s ≤ J i :=
      impurity_chord hs0 (hsb i) (hJlinear i) (hJquad i)
    have hA : 2 * (1 - s) * (∑ i, a i) ≤ ∑ i, I i := by
      simpa only [mul_sum] using sum_le_sum (s := univ) fun i _ => hApoint i
    have hB : (1 - 2 * s) * (∑ i, b i) + 7 * s ≤ ∑ i, J i := by
      have h := sum_le_sum (s := univ) fun i _ => hBpoint i
      simpa [sum_add_distrib, ← mul_sum] using h
    have hweighted := mul_nonneg (show 0 ≤ 1 - 2 * s by linarith)
      (sub_nonneg.mpr htotal)
    have hbound : 26 / 7 + 2 * s / 7 ≤ (∑ i, I i) + ∑ i, J i := by
      nlinarith
    by_contra hnot
    have hU : (∑ i, I i) + ∑ i, J i ≤ 922 / 245 := le_of_not_gt hnot
    have hseq : s = 6 / 35 := by linarith
    subst s
    have htotal_eq : (∑ i, a i) + ∑ i, b i = 20 / 7 := by nlinarith
    have ha_eq : (∑ i, a i) = 24 / 35 := by linarith
    have hb_eq : (∑ i, b i) = 76 / 35 := by linarith
    have hJsum : (∑ i, J i) = (23 / 35) * (∑ i, b i) + 6 / 5 := by
      nlinarith
    have hBsum : (∑ i, ((1 - 2 * (6 / 35 : ℝ)) * b i + 6 / 35)) =
        (23 / 35) * (∑ i, b i) + 6 / 5 := by
      rw [sum_add_distrib, ← mul_sum]
      norm_num
    have hpoint_eq (i : Fin 7) : J i = (23 / 35) * b i + 6 / 35 := by
      have hsingle := single_le_sum
        (s := (univ : Finset (Fin 7)))
        (f := fun j => J j - ((1 - 2 * (6 / 35 : ℝ)) * b j + 6 / 35))
        (fun j _ => sub_nonneg.mpr (hBpoint j)) (mem_univ i)
      rw [sum_sub_distrib, hJsum, hBsum] at hsingle
      have hl := hBpoint i
      nlinarith
    have hb_values (i : Fin 7) : b i = 6 / 35 ∨ b i = 1 / 2 := by
      have heq := hpoint_eq i
      have hhi : b i ≤ 1 / 2 := by linarith [hJlinear i]
      by_cases he : b i = 6 / 35
      · exact Or.inl he
      · right
        by_contra hne
        have hlo : 6 / 35 < b i := lt_of_le_of_ne (hsb i) (Ne.symm he)
        have hlt : b i < 1 / 2 := lt_of_le_of_ne hhi hne
        have hprod := mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hlt)
        nlinarith [hJquad i]
    let k := (univ.filter fun i : Fin 7 => b i = 1 / 2).card
    have hb_count : (∑ i, b i) = 6 / 5 + (k : ℝ) * (23 / 70) := by
      calc
        _ = ∑ i, ((6 / 35 : ℝ) + if b i = 1 / 2 then 23 / 70 else 0) := by
          apply sum_congr rfl
          intro i _
          rcases hb_values i with hi | hi <;> simp [hi] <;> norm_num
        _ = _ := by simp [sum_add_distrib, sum_ite, k]; norm_num
    have hk_real : 23 * (k : ℝ) = 68 := by linarith
    have hk_nat : 23 * k = 68 := by exact_mod_cast hk_real
    omega
  · have hb_sum : 7 * s ≤ ∑ i, b i := by
      have h := sum_le_sum (s := univ) fun i _ => hsb i
      simpa using h
    have hI := sum_le_sum (s := univ) fun i _ => hIlinear i
    have hJ := sum_le_sum (s := univ) fun i _ => hJlinear i
    linarith

/-- Rank six already has a stronger impurity estimate. -/
theorem rank_six_impurity {U : ℝ} (hU : 110 / 23 ≤ U) : 922 / 245 < U := by
  linarith

/-- A positive convex combination preserves the strict sector bound. -/
theorem weighted_impurity {n : ℕ} (p U : Fin (n + 1) → ℝ)
    (hp : ∀ i, 0 < p i) (hmass : ∑ i, p i = 1)
    (hU : ∀ i, 922 / 245 < U i) :
    922 / 245 < ∑ i, p i * U i := by
  have h := sum_lt_sum
    (s := (univ : Finset (Fin (n + 1))))
    (f := fun i => p i * (922 / 245 : ℝ)) (g := fun i => p i * U i)
    (fun i _ => le_of_lt (mul_lt_mul_of_pos_left (hU i) (hp i)))
    ⟨0, mem_univ 0, mul_lt_mul_of_pos_left (hU 0) (hp 0)⟩
  simpa [← sum_mul, hmass] using h

/-- The Weyl-trial variational inequality gives the stated strict positive-gap
bound once the sector impurity estimate has been obtained. -/
theorem variational_gap_bound {Δ U : ℝ}
    (hU : 922 / 245 < U) (htrial : Δ * (66 + 3 * U) ≤ 36) :
    Δ < 245 / 526 := by
  by_contra hn
  have hΔ : 245 / 526 ≤ Δ := le_of_not_gt hn
  have hprod := mul_nonneg (sub_nonneg.mpr hΔ)
    (show 0 ≤ 66 + 3 * U by linarith)
  nlinarith

/-- Combined finite-sector result; the only operator-level input is the
explicit trial-energy inequality. -/
theorem weighted_variational_gap_bound {n : ℕ} (p U : Fin (n + 1) → ℝ) (Δ : ℝ)
    (hp : ∀ i, 0 < p i) (hmass : ∑ i, p i = 1)
    (hU : ∀ i, 922 / 245 < U i)
    (htrial : Δ * (66 + 3 * ∑ i, p i * U i) ≤ 36) :
    Δ < 245 / 526 :=
  variational_gap_bound (weighted_impurity p U hp hmass hU) htrial

end AME113Results.ParentPositiveGap
