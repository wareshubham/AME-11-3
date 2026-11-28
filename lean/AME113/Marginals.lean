import AME113.Defs
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Marginal identities for AME(11,3) states

For an $\mathrm{AME}(11,3)$ state `ψ`, every reduction to five parties is maximally mixed. We turn
this into statements about the weights `‖ψ y‖ ^ 2`:

* `ame_entry` : the matrix entries of the reduction to the parties that a permutation sends to the
  first five slots, as a sum over the remaining six parties;
* `marginal_eq` : for every set `T` of at most five parties and every configuration `x`, the total
  weight of the configurations that agree with `x` on `T` is `3 ^ (-|T|)`;
* `offdiag_eq_zero` : the vanishing of the off-diagonal entries, in the same form;
* `profile_eq` : the double-counting identities
  `∑ y, C(11 - d(x,y), k) ‖ψ y‖² = C(11, k) 3^(-k)` for `k ≤ 5`, where `d` is the Hamming distance.
-/

open scoped BigOperators
open Finset

namespace OpenQuantumProblem35
namespace AME113

/-- The parties that `π` sends to the first five slots, and the others: a configuration is the same
as a configuration on the first five slots together with one on the last six. -/
def splitEquiv (π : Equiv.Perm (Fin 11)) : Config 5 3 × Config 6 3 ≃ Config 11 3 where
  toFun p := permuteConfig π (combineFirst (n := 11) (d := 3) 5 (by norm_num) p.1 p.2)
  invFun y := (fun i => y (π.symm (leftIndex (by norm_num : 5 ≤ 11) i)),
    fun j => y (π.symm (rightIndex (by norm_num : 5 ≤ 11) j)))
  left_inv p := by
    rcases p with ⟨a, z⟩
    ext i <;> simp [permuteConfig]
  right_inv y := by
    funext j
    simp only [permuteConfig, combineFirst]
    split_ifs with h
    · have : leftIndex (by norm_num : 5 ≤ 11) ⟨(π j).1, h⟩ = π j := Fin.ext rfl
      simp [this]
    · have : rightIndex (by norm_num : 5 ≤ 11) ⟨(π j).1 - 5, by omega⟩ = π j := by
        ext; simp [rightIndex]; omega
      simp [this]

lemma splitEquiv_apply (π : Equiv.Perm (Fin 11)) (a : Config 5 3) (z : Config 6 3) :
    splitEquiv π (a, z) =
      permuteConfig π (combineFirst (n := 11) (d := 3) 5 (by norm_num) a z) := rfl

/-- A sum over all configurations, split along `splitEquiv π`. -/
lemma sum_split {M : Type*} [AddCommMonoid M] (π : Equiv.Perm (Fin 11)) (F : Config 11 3 → M) :
    ∑ y, F y = ∑ a : Config 5 3, ∑ z : Config 6 3, F (splitEquiv π (a, z)) := by
  rw [← Fintype.sum_prod_type', ← (splitEquiv π).sum_comp]

/-- The entries of the reduction of an AME(11,3) state to the parties that `π` sends to the first
five slots. -/
lemma ame_entry {ψ : StateVector 11 3} (hψ : IsAME ψ) (π : Equiv.Perm (Fin 11))
    (a b : Config 5 3) :
    ∑ z : Config 6 3, ψ (splitEquiv π (a, z)) * star (ψ (splitEquiv π (b, z))) =
      if a = b then (243 : ℂ)⁻¹ else 0 := by
  have h : reducedDensityFirst (n := 11) (d := 3) 5 (by norm_num) (permuteState π ψ) =
      maximallyMixed 5 3 := hψ.2 π
  have h' := congrFun (congrFun h a) b
  rw [maximallyMixed_apply, card_config] at h'
  simp only [reducedDensityFirst, permuteState_apply] at h'
  rw [show ((3 ^ 5 : ℕ) : ℂ) = 243 by norm_num] at h'
  exact h'

/-- `ψ y * star (ψ y)` is the real number `‖ψ y‖ ^ 2`. -/
lemma mul_star_self_eq (w : ℂ) : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  ring

/-- For every set of five parties there is a permutation sending exactly those parties to the
first five slots. -/
lemma exists_perm_of_card_eq_five (T : Finset (Fin 11)) (hT : T.card = 5) :
    ∃ π : Equiv.Perm (Fin 11), ∀ j, (π j).1 < 5 ↔ j ∈ T := by
  have hcard : Fintype.card {j // j ∈ T} = Fintype.card {i : Fin 11 // i.1 < 5} := by
    rw [Fintype.card_coe, hT]
    rfl
  let e := Fintype.equivOfCardEq hcard
  refine ⟨e.extendSubtype, fun j => ?_⟩
  by_cases hj : j ∈ T
  · exact iff_of_true (e.extendSubtype_mem j hj) hj
  · exact iff_of_false (e.extendSubtype_not_mem j hj) hj

/-- If `π` sends exactly the parties of `T` to the first five slots, then a configuration
`splitEquiv π (a, z)` agrees with `x` on `T` exactly when `a` is the restriction of `x`. -/
lemma splitEquiv_agree_iff (π : Equiv.Perm (Fin 11)) (T : Finset (Fin 11))
    (hπ : ∀ j, (π j).1 < 5 ↔ j ∈ T) (x : Config 11 3) (a : Config 5 3) (z : Config 6 3) :
    (∀ j ∈ T, splitEquiv π (a, z) j = x j) ↔
      a = fun i => x (π.symm (leftIndex (by norm_num : 5 ≤ 11) i)) := by
  constructor
  · intro hc
    funext i
    have hj : π.symm (leftIndex (by norm_num : 5 ≤ 11) i) ∈ T := by
      rw [← hπ]
      simp [leftIndex, i.2]
    have := hc _ hj
    simpa [splitEquiv_apply, permuteConfig] using this
  · rintro rfl j hj
    have hlt : (π j).1 < 5 := (hπ j).2 hj
    have hidx : leftIndex (by norm_num : 5 ≤ 11) ⟨(π j).1, hlt⟩ = π j := Fin.ext rfl
    simp only [splitEquiv_apply, permuteConfig, combineFirst, hlt, dif_pos, hidx,
      Equiv.symm_apply_apply]

/-- The weight of the configurations that agree with `x` on a set of exactly five parties is
`1/243`. -/
lemma marginal_eq_of_card_eq_five {ψ : StateVector 11 3} (hψ : IsAME ψ) (T : Finset (Fin 11))
    (hT : T.card = 5) (x : Config 11 3) :
    ∑ y : Config 11 3, (if ∀ j ∈ T, y j = x j then ‖ψ y‖ ^ 2 else 0) = 1 / 243 := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq_five T hT
  set a : Config 5 3 := fun i => x (π.symm (leftIndex (by norm_num : 5 ≤ 11) i)) with ha
  rw [sum_split π]
  simp_rw [splitEquiv_agree_iff π T hπ x, ← ha]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h := ame_entry hψ π a a
  simp only [if_true, mul_star_self_eq] at h
  rw [← Complex.ofReal_sum] at h
  have h2 : ((∑ z : Config 6 3, ‖ψ (splitEquiv π (a, z))‖ ^ 2 : ℝ) : ℂ) = ((1 / 243 : ℝ) : ℂ) := by
    rw [h]; norm_num
  exact_mod_cast h2

/-- **Off-diagonal entries.** Let `T` be a set of five parties and let `x`, `y` be configurations
that differ somewhere on `T`. Then the sum over the configurations `z` that agree with `x` on `T`
of `ψ z` times the conjugate amplitude of `z` with its `T`-part replaced by that of `y` vanishes. -/
lemma offdiag_eq_zero {ψ : StateVector 11 3} (hψ : IsAME ψ) (T : Finset (Fin 11))
    (hT : T.card = 5) (x y : Config 11 3) (hxy : ∃ j ∈ T, x j ≠ y j) :
    ∑ z : Config 11 3, (if ∀ j ∈ T, z j = x j then
      ψ z * star (ψ (fun j => if j ∈ T then y j else z j)) else 0) = 0 := by
  obtain ⟨π, hπ⟩ := exists_perm_of_card_eq_five T hT
  set a : Config 5 3 := fun i => x (π.symm (leftIndex (by norm_num : 5 ≤ 11) i)) with ha
  set b : Config 5 3 := fun i => y (π.symm (leftIndex (by norm_num : 5 ≤ 11) i)) with hb
  have hab : a ≠ b := by
    obtain ⟨j, hj, hne⟩ := hxy
    intro h
    have hlt : (π j).1 < 5 := (hπ j).2 hj
    have := congrFun h ⟨(π j).1, hlt⟩
    have hidx : leftIndex (by norm_num : 5 ≤ 11) ⟨(π j).1, hlt⟩ = π j := Fin.ext rfl
    simp only [ha, hb, hidx, Equiv.symm_apply_apply] at this
    exact hne this
  have hmerge : ∀ z : Config 6 3,
      (fun j => if j ∈ T then y j else splitEquiv π (a, z) j) = splitEquiv π (b, z) := by
    intro z
    funext j
    by_cases hj : j ∈ T
    · have hlt : (π j).1 < 5 := (hπ j).2 hj
      have hidx : leftIndex (by norm_num : 5 ≤ 11) ⟨(π j).1, hlt⟩ = π j := Fin.ext rfl
      simp only [hj, if_true, splitEquiv_apply, permuteConfig, combineFirst, hlt, dif_pos, hb,
        hidx, Equiv.symm_apply_apply]
    · have hge : ¬ (π j).1 < 5 := fun h => hj ((hπ j).1 h)
      simp only [hj, if_false, splitEquiv_apply, permuteConfig, combineFirst, hge, dif_neg,
        not_false_eq_true]
  rw [sum_split π]
  simp_rw [splitEquiv_agree_iff π T hπ x, ← ha]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [hmerge]
  have h := ame_entry hψ π a b
  rw [if_neg hab] at h
  exact h

/-- The weight of the configurations that agree with `x` on a set `T` of at most five parties is
`3 ^ (-|T|)`. -/
lemma marginal_eq {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    ∀ (k : ℕ) (T : Finset (Fin 11)), T.card + k = 5 → ∀ x : Config 11 3,
      ∑ y : Config 11 3, (if ∀ j ∈ T, y j = x j then ‖ψ y‖ ^ 2 else 0) = (1 / 3 : ℝ) ^ T.card := by
  intro k
  induction k with
  | zero =>
    intro T hT x
    rw [marginal_eq_of_card_eq_five hψ T (by simpa using hT), (by simpa using hT : T.card = 5)]
    norm_num
  | succ k ih =>
    intro T hT x
    have hlt : T.card < Fintype.card (Fin 11) := by simp; omega
    obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ T := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have : T = univ := eq_univ_of_forall hcon
      rw [this, card_univ] at hlt
      exact lt_irrefl _ hlt
    have hsplit : ∀ y : Config 11 3,
        (if ∀ j ∈ T, y j = x j then ‖ψ y‖ ^ 2 else 0) =
          ∑ c : Fin 3, (if ∀ j ∈ insert j0 T, y j = Function.update x j0 c j
            then ‖ψ y‖ ^ 2 else 0) := by
      intro y
      have hiff : ∀ c : Fin 3, (∀ j ∈ insert j0 T, y j = Function.update x j0 c j) ↔
          (y j0 = c ∧ ∀ j ∈ T, y j = x j) := by
        intro c
        constructor
        · intro h
          refine ⟨by simpa using h j0 (mem_insert_self _ _), fun j hj => ?_⟩
          have hne : j ≠ j0 := fun h' => hj0 (h' ▸ hj)
          simpa [Function.update_of_ne hne] using h j (mem_insert_of_mem hj)
        · rintro ⟨h1, h2⟩ j hj
          rcases mem_insert.1 hj with rfl | hj
          · simpa using h1
          · have hne : j ≠ j0 := fun h' => hj0 (h' ▸ hj)
            simpa [Function.update_of_ne hne] using h2 j hj
      simp_rw [hiff]
      by_cases hT' : ∀ j ∈ T, y j = x j
      · rw [if_pos hT']
        simp_rw [and_iff_left hT']
        rw [Finset.sum_ite_eq univ (y j0), if_pos (mem_univ _)]
      · rw [if_neg hT']
        symm
        apply Finset.sum_eq_zero
        intro c _
        rw [if_neg]
        exact fun h => hT' h.2
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hcard : (insert j0 T).card = T.card + 1 := card_insert_of_notMem hj0
    have hk : (insert j0 T).card + k = 5 := by omega
    simp_rw [ih (insert j0 T) hk, hcard]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_succ]
    ring

lemma marginal_eq_of_card_le {ψ : StateVector 11 3} (hψ : IsAME ψ) (T : Finset (Fin 11))
    (hT : T.card ≤ 5) (x : Config 11 3) :
    ∑ y : Config 11 3, (if ∀ j ∈ T, y j = x j then ‖ψ y‖ ^ 2 else 0) = (1 / 3 : ℝ) ^ T.card :=
  marginal_eq hψ (5 - T.card) T (by omega) x

/-- The number of parties on which two configurations agree. -/
lemma card_agree (x y : Config 11 3) :
    (univ.filter fun j => y j = x j).card = 11 - hammingDist x y := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 11))) (fun j => y j = x j)
  have hd : hammingDist x y = (univ.filter fun j => ¬ y j = x j).card := by
    simp only [hammingDist]
    congr 1
    ext j
    simp [eq_comm]
  rw [card_univ, Fintype.card_fin] at h
  omega

/-- **Double counting.** For `k ≤ 5`, `∑ y, C(11 - d(x,y), k) ‖ψ y‖² = C(11, k) / 3 ^ k`. -/
lemma profile_eq {ψ : StateVector 11 3} (hψ : IsAME ψ) (x : Config 11 3) (k : ℕ) (hk : k ≤ 5) :
    ∑ y : Config 11 3, (Nat.choose (11 - hammingDist x y) k : ℝ) * ‖ψ y‖ ^ 2 =
      (Nat.choose 11 k : ℝ) / 3 ^ k := by
  have hcount : ∀ y : Config 11 3, (Nat.choose (11 - hammingDist x y) k : ℝ) =
      ∑ T ∈ powersetCard k (univ : Finset (Fin 11)), (if ∀ j ∈ T, y j = x j then 1 else 0) := by
    intro y
    rw [← card_agree, ← card_powersetCard, Finset.sum_boole]
    congr 2
    ext T
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact ⟨hcard, fun j hj => (mem_filter.1 (hsub hj)).2⟩
    · rintro ⟨hcard, h⟩
      exact ⟨fun j hj => mem_filter.2 ⟨mem_univ _, h j hj⟩, hcard⟩
  simp_rw [hcount, sum_mul]
  rw [Finset.sum_comm]
  have hT : ∀ T ∈ powersetCard k (univ : Finset (Fin 11)),
      ∑ y : Config 11 3, (if ∀ j ∈ T, y j = x j then (1 : ℝ) else 0) * ‖ψ y‖ ^ 2 =
        (1 / 3 : ℝ) ^ k := by
    intro T hTmem
    have hTcard : T.card = k := (mem_powersetCard.1 hTmem).2
    rw [← hTcard, ← marginal_eq_of_card_le hψ T (by omega) x]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl hT, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div_pow, mul_one_div]

end AME113
end OpenQuantumProblem35
