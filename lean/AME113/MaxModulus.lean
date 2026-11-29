import AME113.Marginals
import AME113.Certificates

/-!
# The max-modulus bound for AME(11,3) states

* `normSq_le` : every amplitude of an $\mathrm{AME}(11,3)$ state satisfies `‖ψ x‖² ≤ 1/729`.
* `eq_zero_of_normSq_eq` : if `‖ψ x‖² = 1/729`, then `ψ` vanishes at Hamming distance
  `1, 2, 3, 4, 7, 10` from `x`.
* `sum_normSq_eq_one` and `le_ncard_support` : the weights sum to `1`, so at least `729`
  amplitudes are nonzero.
-/

open scoped BigOperators
open Finset

namespace OpenQuantumProblem35
namespace AME113

/-- The total weight at Hamming distance `i` from `x`. -/
noncomputable def distMass (ψ : StateVector 11 3) (x : Config 11 3) (i : Fin 12) : ℝ :=
  ∑ y : Config 11 3, if hammingDist x y = (i : ℕ) then ‖ψ y‖ ^ 2 else 0

lemma distMass_nonneg (ψ : StateVector 11 3) (x : Config 11 3) (i : Fin 12) :
    0 ≤ distMass ψ x i :=
  sum_nonneg fun y _ => by split_ifs <;> positivity

lemma distMass_zero (ψ : StateVector 11 3) (x : Config 11 3) :
    distMass ψ x 0 = ‖ψ x‖ ^ 2 := by
  rw [distMass]
  simp only [Fin.val_zero, hammingDist_eq_zero]
  rw [Finset.sum_ite_eq univ x, if_pos (mem_univ _)]

lemma hammingDist_lt_twelve (x y : Config 11 3) : hammingDist x y < 12 := by
  have := hammingDist_le_card_fintype (x := x) (y := y)
  simp only [Fintype.card_fin] at this
  omega

/-- The marginal identities in terms of the distance profile. -/
lemma distMass_marg {ψ : StateVector 11 3} (hψ : IsAME ψ) (x : Config 11 3) (k : Fin 6) :
    ∑ i : Fin 12, (Nat.choose (11 - i) k : ℝ) * distMass ψ x i =
      (Nat.choose 11 k : ℝ) / 3 ^ (k : ℕ) := by
  rw [← profile_eq hψ x k (by omega)]
  simp_rw [distMass, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hlt := hammingDist_lt_twelve x y
  have : ∀ i : Fin 12, (Nat.choose (11 - i) k : ℝ) *
      (if hammingDist x y = (i : ℕ) then ‖ψ y‖ ^ 2 else 0) =
      if (⟨hammingDist x y, hlt⟩ : Fin 12) = i then
        (Nat.choose (11 - hammingDist x y) k : ℝ) * ‖ψ y‖ ^ 2 else 0 := by
    intro i
    by_cases h : hammingDist x y = (i : ℕ)
    · have hi : (⟨hammingDist x y, hlt⟩ : Fin 12) = i := Fin.ext h
      rw [if_pos h, if_pos hi, h]
    · have hi : (⟨hammingDist x y, hlt⟩ : Fin 12) ≠ i := fun h' => h (congrArg Fin.val h')
      rw [if_neg h, if_neg hi, mul_zero]
  simp_rw [this]
  rw [Finset.sum_ite_eq univ, if_pos (mem_univ _)]

/-- **Max-modulus bound.** Every amplitude of an AME(11,3) state has `‖ψ x‖² ≤ 1/729`. -/
theorem normSq_le {ψ : StateVector 11 3} (hψ : IsAME ψ) (x : Config 11 3) :
    ‖ψ x‖ ^ 2 ≤ 1 / 729 := by
  rw [← distMass_zero ψ x]
  exact lam_zero_le (distMass ψ x) (distMass_nonneg ψ x) (distMass_marg hψ x)

/-- **Rigidity.** If `‖ψ x‖² = 1/729`, then `ψ y = 0` whenever the Hamming distance from `x` to
`y` is `1, 2, 3, 4, 7` or `10`. -/
theorem eq_zero_of_normSq_eq {ψ : StateVector 11 3} (hψ : IsAME ψ) {x y : Config 11 3}
    (hx : ‖ψ x‖ ^ 2 = 1 / 729)
    (hxy : hammingDist x y ∈ ({1, 2, 3, 4, 7, 10} : Finset ℕ)) : ψ y = 0 := by
  have hlt := hammingDist_lt_twelve x y
  set i : Fin 12 := ⟨hammingDist x y, hlt⟩ with hi
  have hi0 : i ≠ 0 := by
    intro h
    have : hammingDist x y = 0 := congrArg Fin.val h
    rw [this] at hxy
    simp at hxy
  have hfi : 0 < lpF i := (lpF_pos_iff i hi0).2 hxy
  have hzero := lam_eq_zero_of_heavy (distMass ψ x) (distMass_nonneg ψ x) (distMass_marg hψ x)
    (by rw [distMass_zero, hx]) i hi0 hfi
  have hle : ‖ψ y‖ ^ 2 ≤ distMass ψ x i := by
    have := single_le_sum (f := fun z : Config 11 3 =>
      if hammingDist x z = (i : ℕ) then ‖ψ z‖ ^ 2 else 0)
      (fun z _ => by split_ifs <;> positivity) (mem_univ y)
    simpa [distMass, hi] using this
  have hsq : ‖ψ y‖ ^ 2 = 0 := le_antisymm (hzero ▸ hle) (by positivity)
  have : ‖ψ y‖ = 0 := by
    have := pow_eq_zero_iff (n := 2) (a := ‖ψ y‖) (by norm_num) |>.1 hsq
    exact this
  exact norm_eq_zero.1 this

/-- The weights of an AME(11,3) state sum to `1`. -/
theorem sum_normSq_eq_one {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    ∑ y : Config 11 3, ‖ψ y‖ ^ 2 = 1 := by
  have h := marginal_eq_of_card_le hψ ∅ (by simp) (fun _ => 0)
  simpa using h

/-- Every AME(11,3) state has at least `729` nonzero amplitudes. -/
theorem le_ncard_support {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    729 ≤ {x : Config 11 3 | ψ x ≠ 0}.ncard := by
  classical
  have hset : {x : Config 11 3 | ψ x ≠ 0} = ↑(univ.filter fun x : Config 11 3 => ψ x ≠ 0) := by
    ext x; simp
  rw [hset, Set.ncard_coe_finset]
  have h1 := sum_normSq_eq_one hψ
  have h2 : ∑ y : Config 11 3, ‖ψ y‖ ^ 2 =
      ∑ y ∈ univ.filter fun x : Config 11 3 => ψ x ≠ 0, ‖ψ y‖ ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rfl
    · simp only [ne_eq, not_not] at h
      simp [h]
  have h3 : ∑ y ∈ univ.filter fun x : Config 11 3 => ψ x ≠ 0, ‖ψ y‖ ^ 2 ≤
      ∑ y ∈ univ.filter fun x : Config 11 3 => ψ x ≠ 0, (1 / 729 : ℝ) :=
    sum_le_sum fun y _ => normSq_le hψ y
  rw [sum_const, nsmul_eq_mul] at h3
  have h4 : (1 : ℝ) ≤ ((univ.filter fun x : Config 11 3 => ψ x ≠ 0).card : ℝ) * (1 / 729) := by
    linarith
  have h5 : (729 : ℝ) ≤ ((univ.filter fun x : Config 11 3 => ψ x ≠ 0).card : ℝ) := by
    linarith
  exact_mod_cast h5

end AME113
end OpenQuantumProblem35
