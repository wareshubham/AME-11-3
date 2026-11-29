import AME113Results.WeylDephasing
import Mathlib.Data.Fintype.BigOperators

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators

private theorem commutation_neg_zero {n : ℕ} (a b : PauliLabel n) :
    commutation (-a) b = 0 ↔ commutation a b = 0 := by
  have h : commutation (-a) b = -commutation a b := by
    unfold commutation
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [h, neg_eq_zero]

private theorem sum_over_inverse_pairs {D : Type*} [Fintype D] {n : ℕ}
    (e : Option (D × Bool) ≃ PauliLabel n) (h0 : e none = 0)
    (hneg : ∀ v, e (some (v, true)) = -e (some (v, false)))
    (f : PauliLabel n → ℝ) (hf : ∀ u, f (-u) = f u) :
    (∑ u : PauliLabel n, f u) = f 0 + 2 * ∑ u : D, f (e (some (u, false))) := by
  classical
  rw [← e.sum_comp f, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [h0, Fintype.sum_bool, hneg, hf, sum_add_distrib, two_mul]

/-- Parseval with the identity removed and one representative per inverse pair. -/
theorem weyl_projective_total {D : Type*} [Fintype D] {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 3) (ψ : StateVector n 3)
    (hψ : ∑ x : Config n 3, ‖ψ x‖^2 = 1)
    (e : Option (D × Bool) ≃ PauliLabel n) (h0 : e none = 0)
    (hneg : ∀ v, e (some (v, true)) = -e (some (v, false))) :
    (∑ u : D, ‖expectation ψ (weylMatrix ζ (e (some (u, false))))‖^2) =
      ((Fintype.card (Config n 3) : ℝ) - 1)/2 := by
  let f (u : PauliLabel n) := ‖expectation ψ (weylMatrix ζ u)‖^2
  have hf (u : PauliLabel n) : f (-u) = f u := by
    simp only [f, weyl_expectation_norm_neg hζ.pow_eq_one]
  have he := sum_over_inverse_pairs e h0 hneg f hf
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [weyl_expectation_identity, hψ]
    norm_num
  have ht : ∑ u : PauliLabel n, f u = (Fintype.card (Config n 3) : ℝ) := by
    simpa only [hψ, one_pow, mul_one] using weyl_expectation_parseval hζ ψ
  rw [ht, hf0] at he
  change (∑ u : D, f (e (some (u, false)))) = _
  linarith

/-- Dephasing with the identity removed and only one representative per
inverse pair. A concrete finite labeling can instantiate the equivalence. -/
theorem weyl_projective_dephasing {D : Type*} [Fintype D] {n : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 3) (ψ : StateVector n 3)
    (hψ : ∑ x : Config n 3, ‖ψ x‖^2 = 1)
    (e : Option (D × Bool) ≃ PauliLabel n) (h0 : e none = 0)
    (hneg : ∀ v, e (some (v, true)) = -e (some (v, false)))
    (v : D) :
    let r (w : D) := e (some (w, false))
    (∑ u : D with commutation (r u) (r v) = 0, ‖expectation ψ (weylMatrix ζ (r u))‖^2) =
      ((Fintype.card (Config n 3) : ℝ) - 3)/6 +
        (Fintype.card (Config n 3) : ℝ)/3 * ‖expectation ψ (weylMatrix ζ (r v))‖^2 := by
  classical
  dsimp
  let r (w : D) := e (some (w, false))
  let p (u : PauliLabel n) := ‖expectation ψ (weylMatrix ζ u)‖^2
  let f (u : PauliLabel n) := if commutation u (r v) = 0 then p u else 0
  have hp0 : p 0 = 1 := by
    dsimp [p]
    rw [weyl_expectation_identity, hψ]
    norm_num
  have hf0 : f 0 = 1 := by
    have h : commutation 0 (r v) = 0 := by simp [commutation]
    simp [f, h, hp0]
  have hpneg (u : PauliLabel n) : f (-u) = f u := by
    simp only [f, commutation_neg_zero, p, weyl_expectation_norm_neg hζ.pow_eq_one]
  have hall : ∑ u : PauliLabel n, f u = 1 + 2 * ∑ u : D, f (r u) := by
    rw [sum_over_inverse_pairs e h0 hneg f hpneg, hf0]
  have H := weyl_commuting_expectation_sum hζ ψ hψ (r v)
  rw [Finset.sum_filter] at H
  change 3 * (∑ u : PauliLabel n, f u) =
    (Fintype.card (Config n 3) : ℝ) * (1 + 2*p (r v)) at H
  rw [hall] at H
  simp only [sum_filter]
  change (∑ u : D, f (r u)) = _
  linarith

end AME113Results
