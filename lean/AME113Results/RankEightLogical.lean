import AME113Results.ProjectivePauli
import AME113Results.RankEight

namespace AME113Results.RankEight

open Finset OpenQuantumProblem35
open scoped BigOperators

/-- The logical Weyl label of a recorded projective direction. -/
def logicalLabel (u : Direction) : PauliLabel 3 :=
  fun i => (directionDigit u i.val, directionDigit u (3+i.val))

private def codeLabel (u : PauliLabel 3) : ℕ :=
  243*(u 0).1.val + 81*(u 1).1.val + 27*(u 2).1.val +
    9*(u 0).2.val + 3*(u 1).2.val + (u 2).2.val

private def signedLabel : Option (Direction × Bool) → PauliLabel 3
  | none => 0
  | some (u, s) => if s then -logicalLabel u else logicalLabel u

private def leadingPlace (c : ℕ) : ℕ :=
  if 243 ≤ c then 243 else if 81 ≤ c then 81 else if 27 ≤ c then 27
  else if 9 ≤ c then 9 else if 3 ≤ c then 3 else 1

private def unrank (c : ℕ) : Option (Direction × Bool) :=
  if c = 0 then none else
  let m := leadingPlace c
  let neg := decide (2*m ≤ c)
  let positive := if neg then codeLabel (-fun i : Fin 3 =>
    ((digit 6 c i.val : Trit), (digit 6 c (3+i.val) : Trit))) else c
  let rank := ((m-1)/2 + positive-m) % 364
  some (⟨rank, Nat.mod_lt _ (by decide)⟩, neg)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem unrank_signed : ∀ o : Option (Direction × Bool),
    unrank (codeLabel (signedLabel o)) = o := by
  decide +kernel

private noncomputable def directionEquiv : Option (Direction × Bool) ≃ PauliLabel 3 := by
  apply Equiv.ofBijective signedLabel
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b he
    exact (unrank_signed a).symm.trans
      ((congrArg (unrank ∘ codeLabel) he).trans (unrank_signed b))
  · norm_num [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, ZMod.card]

private theorem direction_equiv_false (u : Direction) :
    directionEquiv (some (u, false)) = logicalLabel u := rfl

private theorem direction_equiv_neg (u : Direction) :
    directionEquiv (some (u, true)) = -directionEquiv (some (u, false)) := rfl

theorem logicalLabel_ne_zero (u : Direction) : logicalLabel u ≠ 0 := by
  intro h
  have he : directionEquiv (some (u, false)) = directionEquiv none := h
  exact Option.some_ne_none _ (directionEquiv.injective he)

private theorem commute_of_code (v u : Direction) :
    symplecticZero v u = true ↔ commutation (logicalLabel u) (logicalLabel v) = 0 := by
  let s :=
    ((List.range 3).map fun i => directionDigit v i * directionDigit u (3+i) +
      2 * directionDigit v (3+i) * directionDigit u i).sum
  have hs : (s : Trit) = -commutation (logicalLabel u) (logicalLabel v) := by
    simp only [s, List.range_succ, List.range_zero, List.map_append, List.map_singleton,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, commutation,
      Fin.sum_univ_succ, Fin.sum_univ_zero, logicalLabel, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    have ht : (2 : Trit) = -1 := by decide
    rw [ht]
    norm_num [Fin.val_succ]
    ring
  change (s % 3 == 0) = true ↔ _
  rw [beq_iff_eq, ← neg_eq_zero, ← hs, ← ZMod.val_eq_zero (s : Trit), ZMod.val_natCast]

/-- The three-qutrit full label equation yields the recorded rank-eight equations. -/
theorem satisfies_dephasing_of_label_sums (p : PauliLabel 3 → ℝ) (h0 : p 0 = 1)
    (hneg : ∀ u, p (-u) = p u)
    (hdephase : ∀ v, 3 * (∑ u : PauliLabel 3 with commutation u v = 0, p u) =
      27 * (1 + 2*p v)) :
    SatisfiesDephasing (p ∘ logicalLabel) := by
  classical
  intro v
  change ∑ u : Direction, (dephasingEntry v u : ℝ) * p (logicalLabel u) = 4
  have h := projective_dephasing_of_label_sums directionEquiv rfl direction_equiv_neg
    p h0 hneg 27 hdephase v
  simp only [direction_equiv_false] at h
  norm_num at h
  have hsum : (∑ u : Direction, (dephasingEntry v u : ℝ) * p (logicalLabel u)) =
      (∑ u : Direction with commutation (logicalLabel u) (logicalLabel v) = 0, p (logicalLabel u)) -
        9 * p (logicalLabel v) := by
    simp only [dephasingEntry, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Int.cast_ofNat, sub_mul, sum_sub_distrib, sum_filter, ite_mul, one_mul, zero_mul,
      commute_of_code, sum_ite_eq, mem_univ, if_true]
  rw [hsum]
  exact (congrArg (fun z : ℝ => z - 9 * p (logicalLabel v)) h).trans (add_sub_cancel_right _ _)

/-- A pure logical three-qutrit state satisfies the rank-eight dephasing equations. -/
theorem satisfies_dephasing {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (ψ : StateVector 3 3)
    (hψ : ∑ x : Config 3 3, ‖ψ x‖^2 = 1) :
    SatisfiesDephasing (fun u => ‖expectation ψ (weylMatrix ζ (logicalLabel u))‖^2) := by
  let p (u : PauliLabel 3) := ‖expectation ψ (weylMatrix ζ u)‖^2
  have hp0 : p 0 = 1 := by
    dsimp [p]
    rw [weyl_expectation_identity, hψ]
    norm_num
  have hpneg (u : PauliLabel 3) : p (-u) = p u := by
    simp only [p, weyl_expectation_norm_neg hζ.pow_eq_one]
  apply satisfies_dephasing_of_label_sums p hp0 hpneg
  intro v
  have h := weyl_commuting_expectation_sum hζ ψ hψ v
  norm_num [Fintype.card_fun] at h
  exact h

/-- No pure logical state has all the vanishing expectations specified by
any one of the eleven rank-eight certificates. -/
theorem no_logical_state (c : Coordinate) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector 3 3) (hψ : ∑ x : Config 3 3, ‖ψ x‖^2 = 1)
    (hzero : ∀ u word, IsLowWeightRepresentative c u word →
      expectation ψ (weylMatrix ζ (logicalLabel u)) = 0) : False := by
  apply no_solution c _ (satisfies_dephasing hζ ψ hψ)
  intro u word hw
  simp [hzero u word hw]

/-- Lift the recorded coordinate word to its physical shift and phase label. -/
def physicalLabel (c : Coordinate) (u : Direction) (word : ℕ) : PauliLabel 11 :=
  fun i => (digit 11 word i.val, phaseDigit c u word i.val)

private theorem cast_eq_zero_of_lt {x : ℕ} (hx : x < 3) :
    (x : Trit) = 0 ↔ x = 0 := by
  rw [← ZMod.val_eq_zero (x : Trit), ZMod.val_natCast, Nat.mod_eq_of_lt hx]

private theorem phaseDigit_lt (c : Coordinate) (u : Direction) (word i : ℕ) :
    phaseDigit c u word i < 3 := Nat.mod_lt _ (by decide)

private theorem digit_lt (length word index : ℕ) : digit length word index < 3 :=
  Nat.mod_lt _ (by decide)

/-- Physical weight agrees with the certificate's integer weight calculation. -/
theorem physicalLabel_weight (c : Coordinate) (u : Direction) (word : ℕ) :
    pauliWeight (physicalLabel c u word) = physicalWeight c u word := by
  classical
  simp only [pauliWeight, physicalLabel, Prod.mk_eq_zero,
    cast_eq_zero_of_lt (digit_lt 11 word _), cast_eq_zero_of_lt (phaseDigit_lt c u word _),
    physicalWeight]
  have he (i : ℕ) :
      (if digit 11 word i = 0 ∧ phaseDigit c u word i = 0 then (0 : ℕ) else 1) =
        if digit 11 word i != 0 || phaseDigit c u word i != 0 then 1 else 0 := by
    by_cases h : digit 11 word i = 0 <;>
      by_cases h' : phaseDigit c u word i = 0 <;> simp [h, h']
  simp only [he, Fin.sum_univ_succ, Fin.sum_univ_zero, List.range_succ, List.range_zero,
    List.countP_append, List.countP_singleton, List.countP_nil, Fin.val_succ, Fin.val_zero]
  norm_num only [Nat.reduceAdd]
  omega

end AME113Results.RankEight
