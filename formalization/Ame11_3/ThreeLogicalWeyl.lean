import Ame11_3.TwoQutritWeyl
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Ame11_3.ThreeLogicalWeyl

/-- A zero ray has perpendicular weight four. A nonzero ray has at least
eleven perpendicular zero rays when the projected zeros cover the commuting
planes of its four-dimensional quotient. Weighted double counting gives the
global lower bound on the number of zeros. -/
theorem at_least_36_zero_rays {Ray : Type*} [Fintype Ray]
    (perp : Ray → Ray → Prop) [DecidableRel perp] (t : Ray → ℝ)
    (hnonneg : ∀ r, 0 ≤ t r) (hsum : ∑ r, t r = 13)
    (hzero : ∀ z, t z = 0 → (∑ r, if perp r z then t r else 0) = 4)
    (hpencil : ∀ r, t r ≠ 0 →
      11 ≤ (Finset.univ.filter fun z => t z = 0 ∧ perp r z).card) :
    36 ≤ (Finset.univ.filter fun z => t z = 0).card := by
  classical
  let zeros : Finset Ray := Finset.univ.filter fun z => t z = 0
  have hrows : (∑ z ∈ zeros, ∑ r, if perp r z then t r else 0) = 4 * (zeros.card : ℝ) := by
    calc
      (∑ z ∈ zeros, ∑ r, if perp r z then t r else 0) = ∑ _z ∈ zeros, (4 : ℝ) :=
        Finset.sum_congr rfl (fun z hz => hzero z (Finset.mem_filter.mp hz).2)
      _ = 4 * (zeros.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcolumns (r : Ray) : 11 * t r ≤ ∑ z ∈ zeros, if perp r z then t r else 0 := by
    by_cases hr : t r = 0
    · simp [hr]
    have heq : zeros.filter (perp r) = Finset.univ.filter (fun z => t z = 0 ∧ perp r z) := by
      ext z
      simp [zeros]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, heq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpencil r hr) (hnonneg r)
  have hbound := Finset.sum_le_sum (s := (Finset.univ : Finset Ray)) fun r _ => hcolumns r
  rw [← Finset.mul_sum, hsum, Finset.sum_comm, hrows] at hbound
  have hcard : 35 < zeros.card := by
    exact_mod_cast (show (35 : ℝ) < zeros.card by linarith)
  show 36 ≤ zeros.card
  omega

/-- Vanishing of all three phase lifts forces the coefficients in every
measurement sector to vanish. This is the Fourier inversion step. -/
theorem three_point_fourier_zero {K : Type*} [Field K] [CharZero K]
    (ω a b c : K) (hω : ω^2 + ω + 1 = 0)
    (h0 : a + b + c = 0) (h1 : a + ω * b + ω^2 * c = 0)
    (h2 : a + ω^2 * b + ω * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hωne : ω - ω^2 ≠ 0 := by
    intro hz
    have hprod : ω * (1 - ω) = 0 := calc
      _ = ω - ω^2 := by ring
      _ = 0 := hz
    rcases mul_eq_zero.mp hprod with he | he
    · rw [he] at hω
      norm_num at hω
    · have h_one := (sub_eq_zero.mp he).symm
      rw [h_one] at hω
      norm_num at hω
  have hdiff : (ω - ω^2) * (b - c) = 0 := calc
    _ = (a + ω * b + ω^2 * c) - (a + ω^2 * b + ω * c) := by ring
    _ = 0 := by rw [h1, h2, sub_zero]
  have hbc : b = c := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hωne)
  have hsum : ω + ω^2 = -1 := calc
    _ = (ω^2 + ω + 1) - 1 := by ring
    _ = -1 := by rw [hω, zero_sub]
  rw [← hbc] at h1 h0
  have hab : a = b := sub_eq_zero.mp (calc
    a - b = a + (ω + ω^2) * b := by rw [hsum]; ring
    _ = a + ω * b + ω^2 * b := by ring
    _ = 0 := h1)
  have hb : b = 0 := by
    rw [hab] at h0
    have hthree : (3 : K) * b = 0 := calc
      _ = b + b + b := by ring
      _ = 0 := h0
    exact (mul_eq_zero.mp hthree).resolve_left (by norm_num)
  exact ⟨hab.trans hb, hb, hbc.symm.trans hb⟩

end Ame11_3.ThreeLogicalWeyl
