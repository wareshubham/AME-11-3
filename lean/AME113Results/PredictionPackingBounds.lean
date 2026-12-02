import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
Finite Hamming-shell certificates for the aggregate prediction losses.
The moments are for a normalized distribution on the miss count. The
physical reduction from arbitrary product predictions and flat quantum
marginals is separate. The pair packing, Gram and recovery arithmetic
theorems explicitly expose their analytic inputs.
-/

namespace AME113Results.PredictionPackingBounds

open Finset
open scoped BigOperators

private theorem point_mass_le {n : ℕ} (p : Fin (n+1) → ℝ) (hp : ∀ k, 0 ≤ p k)
    (f : Fin (n+1) → ℝ) (hpoint : ∀ k, (if k = 0 then (1 : ℝ) else 0) ≤ f k)
    {cap : ℝ} (hcap : ∑ k, p k*f k ≤ cap) : p 0 ≤ cap := by
  classical
  have h := sum_le_sum (s := (univ : Finset (Fin (n+1)))) fun k _ =>
    mul_le_mul_of_nonneg_left (hpoint k) (hp k)
  have hleft : (∑ k, p k * (if k = 0 then (1 : ℝ) else 0)) = p 0 := by
    simp [mul_ite]
  rw [hleft] at h
  exact h.trans hcap

theorem three_extension_point_cap (p : Fin 6 → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hmass : ∑ k, p k = 1)
    (h1 : ∑ k, p k*(k.val : ℝ)^1 = 10/3)
    (h2 : ∑ k, p k*(k.val : ℝ)^2 = 110/9) :
    p 0 ≤ 2/27 := by
  classical
  have hpoint (k : Fin 6) :
      (if k = 0 then (1 : ℝ) else 0) ≤ (1 + (-7/12 : ℝ)*(k.val : ℝ)^1 + (1/12 : ℝ)*(k.val : ℝ)^2) := by
    fin_cases k <;> norm_num
  apply point_mass_le p hp (fun k => (1 + (-7/12 : ℝ)*(k.val : ℝ)^1 + (1/12 : ℝ)*(k.val : ℝ)^2)) hpoint
  calc
    _ = ∑ k, (p k + (-7/12 : ℝ)*(p k*(k.val : ℝ)^1) + (1/12 : ℝ)*(p k*(k.val : ℝ)^2)) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [hmass, h1, h2]
      norm_num

theorem four_extension_point_cap (p : Fin 9 → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hmass : ∑ k, p k = 1)
    (h1 : ∑ k, p k*(k.val : ℝ)^1 = 16/3)
    (h2 : ∑ k, p k*(k.val : ℝ)^2 = 272/9)
    (h3 : ∑ k, p k*(k.val : ℝ)^3 = 1616/9)
    (h4 : ∑ k, p k*(k.val : ℝ)^4 = 29936/27) :
    p 0 ≤ 19/2835 := by
  classical
  have hpoint (k : Fin 9) :
      (if k = 0 then (1 : ℝ) else 0) ≤ (1 + (-319/420 : ℝ)*(k.val : ℝ)^1 + (179/840 : ℝ)*(k.val : ℝ)^2 + (-11/420 : ℝ)*(k.val : ℝ)^3 + (1/840 : ℝ)*(k.val : ℝ)^4) := by
    fin_cases k <;> norm_num
  apply point_mass_le p hp (fun k => (1 + (-319/420 : ℝ)*(k.val : ℝ)^1 + (179/840 : ℝ)*(k.val : ℝ)^2 + (-11/420 : ℝ)*(k.val : ℝ)^3 + (1/840 : ℝ)*(k.val : ℝ)^4)) hpoint
  calc
    _ = ∑ k, (p k + (-319/420 : ℝ)*(p k*(k.val : ℝ)^1) + (179/840 : ℝ)*(p k*(k.val : ℝ)^2) + (-11/420 : ℝ)*(p k*(k.val : ℝ)^3) + (1/840 : ℝ)*(p k*(k.val : ℝ)^4)) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [hmass, h1, h2, h3, h4]
      norm_num

theorem five_extension_point_cap (p : Fin 10 → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hmass : ∑ k, p k = 1)
    (h1 : ∑ k, p k*(k.val : ℝ)^1 = 6)
    (h2 : ∑ k, p k*(k.val : ℝ)^2 = 38)
    (h3 : ∑ k, p k*(k.val : ℝ)^3 = 754/3)
    (h4 : ∑ k, p k*(k.val : ℝ)^4 = 5170/3) :
    p 0 ≤ 1/210 := by
  classical
  have hpoint (k : Fin 10) :
      (if k = 0 then (1 : ℝ) else 0) ≤ (1 + (-201/280 : ℝ)*(k.val : ℝ)^1 + (211/1120 : ℝ)*(k.val : ℝ)^2 + (-3/140 : ℝ)*(k.val : ℝ)^3 + (1/1120 : ℝ)*(k.val : ℝ)^4) := by
    fin_cases k <;> norm_num
  apply point_mass_le p hp (fun k => (1 + (-201/280 : ℝ)*(k.val : ℝ)^1 + (211/1120 : ℝ)*(k.val : ℝ)^2 + (-3/140 : ℝ)*(k.val : ℝ)^3 + (1/1120 : ℝ)*(k.val : ℝ)^4)) hpoint
  calc
    _ = ∑ k, (p k + (-201/280 : ℝ)*(p k*(k.val : ℝ)^1) + (211/1120 : ℝ)*(p k*(k.val : ℝ)^2) + (-3/140 : ℝ)*(p k*(k.val : ℝ)^3) + (1/1120 : ℝ)*(p k*(k.val : ℝ)^4)) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [hmass, h1, h2, h3, h4]
      norm_num

theorem six_extension_point_cap (p : Fin 11 → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hmass : ∑ k, p k = 1)
    (h1 : ∑ k, p k*(k.val : ℝ)^1 = 20/3)
    (h2 : ∑ k, p k*(k.val : ℝ)^2 = 140/3)
    (h3 : ∑ k, p k*(k.val : ℝ)^3 = 340)
    (h4 : ∑ k, p k*(k.val : ℝ)^4 = 23060/9) :
    p 0 ≤ 1/243 := by
  classical
  have hpoint (k : Fin 11) :
      (if k = 0 then (1 : ℝ) else 0) ≤ (1 + (-217/360 : ℝ)*(k.val : ℝ)^1 + (289/2160 : ℝ)*(k.val : ℝ)^2 + (-7/540 : ℝ)*(k.val : ℝ)^3 + (1/2160 : ℝ)*(k.val : ℝ)^4) := by
    fin_cases k <;> norm_num
  apply point_mass_le p hp (fun k => (1 + (-217/360 : ℝ)*(k.val : ℝ)^1 + (289/2160 : ℝ)*(k.val : ℝ)^2 + (-7/540 : ℝ)*(k.val : ℝ)^3 + (1/2160 : ℝ)*(k.val : ℝ)^4)) hpoint
  calc
    _ = ∑ k, (p k + (-217/360 : ℝ)*(p k*(k.val : ℝ)^1) + (289/2160 : ℝ)*(p k*(k.val : ℝ)^2) + (-7/540 : ℝ)*(p k*(k.val : ℝ)^3) + (1/2160 : ℝ)*(p k*(k.val : ℝ)^4)) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [hmass, h1, h2, h3, h4]
      norm_num


/-- The lower bound obtained by summing the exact radius-one overlap
inequality; its two operator-overlap inputs are not assumed as axioms. -/
theorem pair_packing_loss (e overlap : ℝ)
    (hlower : (22/9)*27 ≤ overlap)
    (hupper : overlap ≤ (20/3)*27^2*e) :
    11/810 ≤ e := by linarith

/-- Conversion from the four Hamming point caps to aggregate loss bounds.
The individual entries are normalized prediction success probabilities. -/
theorem aggregate_prediction_losses
    (s3 s4 s5 s6 l3 l4 l5 l6 : ℝ)
    (hc3 : s3 ≤ 9*(2/27))
    (hc4 : s4 ≤ 81*(19/2835))
    (hc5 : s5 ≤ 81*(1/210))
    (hc6 : s6 ≤ 81*(1/243))
    (hu3 : 1-s3 ≤ l3) (hu4 : 1-s4 ≤ l4)
    (hu5 : 1-s5 ≤ l5) (hu6 : 1-s6 ≤ l6) :
    1/3 ≤ l3 ∧ 16/35 ≤ l4 ∧ 43/70 ≤ l5 ∧ 2/3 ≤ l6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Final arithmetic of the common erasure recovery bound. -/
theorem erasure_fidelity_bound (e b F : ℝ)
    (hb : b^2 ≤ 432*e) (hF : 1-9*b^2/81 ≤ F) :
    1-48*e ≤ F := by linarith

/-- Final uniform Fourier bound from the eight squared spectral deviations.
The local commutator and fourth-moment identities remain explicit inputs. -/
theorem neighboring_fourth_bound (e v : ℝ) (d : Fin 8 → ℝ)
    (hd : ∀ i, d i^2 ≤ 64*e)
    (hv : v-1/6 = (∑ i, d i^2)/9) :
    0 ≤ v-1/6 ∧ v-1/6 ≤ (512/9)*e := by
  have hlo : 0 ≤ ∑ i, d i^2 := sum_nonneg fun i _ => sq_nonneg _
  have hhi : (∑ i, d i^2) ≤ 8*(64*e) := by
    have h := sum_le_sum (s := (univ : Finset (Fin 8))) fun i _ => hd i
    simpa using h
  constructor <;> linarith

end AME113Results.PredictionPackingBounds
