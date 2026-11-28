import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact LP certificates for absolutely maximally entangled states of eleven qutrits

Fix a computational-basis configuration `x` of an AME(11,3) state and let `lam i` be the total
weight `‖ψ y‖²` of the configurations `y` at Hamming distance `i` from `x`. Uniform 5-party marginals
give the identities `∑ᵢ C(11-i,k) lam i = C(11,k) / 3^k` for `k ≤ 5` (`AME113.profile_eq`).

* `lam_zero_le` : every nonnegative solution has `lam 0 ≤ 1/729` (max-modulus bound).
* `lam_eq_zero_of_heavy` : if `lam 0 = 1/729`, then `lam i = 0` for `i ∈ {1,2,3,4,7,10}`.

Both follow from the certificate polynomial `lpF(i) = -(i-5)(i-6)(i-8)(i-9)(i-11)/23760`. Its finite
identities are checked by kernel evaluation over `ℚ` and then transferred to `ℝ`.
-/

namespace OpenQuantumProblem35
namespace AME113

open Finset

/-- The certificate polynomial. -/
def lpF (i : ℕ) : ℚ :=
  -(((i : ℚ) - 5) * ((i : ℚ) - 6) * ((i : ℚ) - 8) * ((i : ℚ) - 9) * ((i : ℚ) - 11)) / 23760

/-- Dual multipliers of the marginal identities. -/
def lpY : Fin 6 → ℚ := ![0, 1/594, -1/297, 1/198, -1/165, 1/198]

/-- `lpF` is a combination of the marginal identities. -/
theorem lpF_eq_dual : ∀ i : Fin 12, lpF i = ∑ k : Fin 6, lpY k * (Nat.choose (11 - i) k : ℚ) := by
  decide +kernel

theorem lpF_zero : lpF 0 = 1 := by norm_num [lpF]

theorem lpF_nonneg : ∀ i : Fin 12, 0 ≤ lpF i := by
  decide +kernel

/-- `lpF` is strictly positive exactly at the distances `1, 2, 3, 4, 7, 10`. -/
theorem lpF_pos_iff :
    ∀ i : Fin 12, i ≠ 0 → (0 < lpF i ↔ (i : ℕ) ∈ ({1, 2, 3, 4, 7, 10} : Finset ℕ)) := by
  decide +kernel

/-- The value of the dual: `∑ₖ lpY k · C(11,k) / 3^k = 1/729`. -/
theorem dual_value : ∑ k : Fin 6, lpY k * ((Nat.choose 11 k : ℚ) / 3 ^ (k : ℕ)) = 1 / 729 := by
  decide +kernel

/-! ### The max-modulus bound and its equality case over `ℝ` -/

/-- The certificate polynomial, as a real number. -/
noncomputable def lpFR (i : ℕ) : ℝ := (lpF i : ℝ)

theorem lpFR_eq_dual (i : Fin 12) :
    lpFR i = ∑ k : Fin 6, (lpY k : ℝ) * (Nat.choose (11 - i) k : ℝ) := by
  rw [lpFR, lpF_eq_dual i]
  push_cast
  rfl

theorem lpFR_nonneg (i : Fin 12) : 0 ≤ lpFR i := by
  rw [lpFR]
  exact_mod_cast lpF_nonneg i

theorem lpFR_zero : lpFR ((0 : Fin 12) : ℕ) = 1 := by
  rw [lpFR]
  exact_mod_cast lpF_zero

theorem dual_value_real :
    ∑ k : Fin 6, (lpY k : ℝ) * ((Nat.choose 11 k : ℝ) / 3 ^ (k : ℕ)) = 1 / 729 := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) dual_value
  push_cast at h
  exact h

/-- Weak duality: for every profile satisfying the marginal identities, `∑ᵢ lpF(i) lam i = 1/729`. -/
theorem sum_lpFR_mul (lam : Fin 12 → ℝ)
    (hmarg : ∀ k : Fin 6,
      ∑ i : Fin 12, (Nat.choose (11 - i) k : ℝ) * lam i = (Nat.choose 11 k : ℝ) / 3 ^ (k : ℕ)) :
    ∑ i : Fin 12, lpFR i * lam i = 1 / 729 := by
  calc ∑ i : Fin 12, lpFR i * lam i
      = ∑ i : Fin 12, ∑ k : Fin 6, (lpY k : ℝ) * ((Nat.choose (11 - i) k : ℝ) * lam i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [lpFR_eq_dual i, sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin 6, (lpY k : ℝ) * ∑ i : Fin 12, (Nat.choose (11 - i) k : ℝ) * lam i := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => by rw [mul_sum]
    _ = ∑ k : Fin 6, (lpY k : ℝ) * ((Nat.choose 11 k : ℝ) / 3 ^ (k : ℕ)) := by
        exact sum_congr rfl fun k _ => by rw [hmarg k]
    _ = 1 / 729 := dual_value_real

/-- **Max-modulus bound.** A nonnegative mass profile satisfying the marginal identities has
`lam 0 ≤ 1/729`. -/
theorem lam_zero_le (lam : Fin 12 → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hmarg : ∀ k : Fin 6,
      ∑ i : Fin 12, (Nat.choose (11 - i) k : ℝ) * lam i = (Nat.choose 11 k : ℝ) / 3 ^ (k : ℕ)) :
    lam 0 ≤ 1 / 729 := by
  have h := sum_lpFR_mul lam hmarg
  have hle : lpFR (0 : Fin 12) * lam 0 ≤ ∑ i : Fin 12, lpFR i * lam i :=
    single_le_sum (f := fun i : Fin 12 => lpFR i * lam i)
      (fun i _ => mul_nonneg (lpFR_nonneg i) (hlam i)) (mem_univ 0)
  rw [lpFR_zero, one_mul, h] at hle
  exact hle

/-- **Rigidity at the maximum.** If `lam 0 = 1/729`, then `lam i = 0` wherever `lpF i > 0`. -/
theorem lam_eq_zero_of_heavy (lam : Fin 12 → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (hmarg : ∀ k : Fin 6,
      ∑ i : Fin 12, (Nat.choose (11 - i) k : ℝ) * lam i = (Nat.choose 11 k : ℝ) / 3 ^ (k : ℕ))
    (hheavy : lam 0 = 1 / 729) (i : Fin 12) (hi : i ≠ 0) (hfi : 0 < lpF i) : lam i = 0 := by
  have h := sum_lpFR_mul lam hmarg
  have hsplit : ∑ j : Fin 12, lpFR j * lam j =
      lpFR (0 : Fin 12) * lam 0 + ∑ j ∈ (univ : Finset (Fin 12)).erase 0, lpFR j * lam j :=
    (add_sum_erase (univ : Finset (Fin 12)) (fun j : Fin 12 => lpFR j * lam j)
      (mem_univ (0 : Fin 12))).symm
  rw [hsplit, lpFR_zero, one_mul, hheavy] at h
  have hrest : ∑ j ∈ univ.erase (0 : Fin 12), lpFR j * lam j = 0 := by linarith
  have hterm := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (lpFR_nonneg j) (hlam j)).1
    hrest i (mem_erase.2 ⟨hi, mem_univ i⟩)
  have hfiR : 0 < lpFR i := by
    rw [lpFR]
    exact_mod_cast hfi
  rcases mul_eq_zero.1 hterm with h0 | h0
  · exact absurd h0 hfiR.ne'
  · exact h0

end AME113
end OpenQuantumProblem35
