import Ame11_3.TwoQutritWeyl
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Ame11_3.TwoQutritWeyl

/-- Twice the weight of the exact rational point in the linear relaxation. -/
def linearWitness (r : Ray) : ℤ :=
  if ([4, 5, 10, 15, 20, 24, 34, 35] : List Ray).contains r then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The squared-expectation identities and the plane-zero constraints are
consistent. The weights of the witness are given in units of one half. -/
theorem linearWitness_valid :
    (∀ r, 0 ≤ linearWitness r ∧ linearWitness r ≤ 2) ∧
    (∑ r : Ray, linearWitness r) = 8 ∧
    (∀ v : Ray, (∑ r : Ray, if pairing (label v) (label r) = 0 then linearWitness r else 0)
        - 3 * linearWitness v = 2) ∧
    commutingPlanes.all (fun l => l.any (fun r => linearWitness r == 0)) = true := by
  decide +kernel

/-- If every Fourier triple through a distinguished nonzero ray has a zero,
the three sector probabilities and the absolute conditional expectations
satisfy the pointwise triangle inequalities given here. One-qutrit purity
provides the unit squared norms. -/
theorem sectorProbability_le_half {ι : Type*} [Fintype ι]
    (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hprob : p + q + r = 1) (a b c : ι → ℝ)
    (ha : ∑ i, (a i)^2 = 1) (hb : ∑ i, (b i)^2 = 1) (hc : ∑ i, (c i)^2 = 1)
    (hna : ∀ i, 0 ≤ a i)
    (htri : ∀ i, p * a i ≤ q * b i + r * c i) :
    p ≤ 1 / 2 := by
  have hfirst : ∑ i, (p * a i)^2 ≤ ∑ i, (q * b i + r * c i)^2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hn : 0 ≤ p * a i := mul_nonneg hp (hna i)
    nlinarith [mul_nonneg (sub_nonneg.mpr (htri i)) (add_nonneg ((htri i).trans' hn) hn)]
  have hsecond : ∑ i, (q * b i + r * c i)^2 ≤
      ∑ i, (q + r) * (q * (b i)^2 + r * (c i)^2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (mul_nonneg hq hr) (sq_nonneg (b i - c i))]
  have hleft : ∑ i, (p * a i)^2 = p^2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ha, mul_one]
  have hright : ∑ i, (q + r) * (q * (b i)^2 + r * (c i)^2) = (q + r)^2 := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb, hc]
    ring
  have hsquare := hfirst.trans hsecond
  rw [hleft, hright] at hsquare
  by_contra! hgt
  nlinarith [mul_pos (show 0 < p - (q + r) by linarith) (show 0 < p + (q + r) by linarith)]

/-- The three-outcome probability cap bounds the squared Weyl expectation.
The expression on the left is the squared modulus of the corresponding
Fourier coefficient of the outcome distribution. -/
theorem squaredExpectation_le_quarter (p : Fin 3 → ℝ)
    (hprob : ∑ i, p i = 1) (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1 / 2) :
    (3 * (∑ i, (p i)^2) - 1) / 2 ≤ 1 / 4 := by
  have hbound : ∑ i, (p i)^2 ≤ ∑ i, (1 / 2 : ℝ) * p i := by
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [mul_nonneg (h i).1 (sub_nonneg.mpr (h i).2)]
  rw [← Finset.mul_sum, hprob] at hbound
  linarith

end Ame11_3.TwoQutritWeyl
