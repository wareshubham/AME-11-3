import AME113Results.ProjectivePauli
import AME113Results.RankNineGeometry
import AME113Results.SectorDephasing
import Mathlib.FieldTheory.Finiteness

namespace AME113Results.RankNine

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

private def logicalDigit (u : Direction) (i : ℕ) : ℕ :=
  directions[u.val]! / 3^(3-i) % 3

/-- Weyl label for the representative of a two-qutrit projective direction. -/
def logicalLabel (u : Direction) : PauliLabel 2 :=
  fun i => (logicalDigit u i.val, logicalDigit u (2+i.val))

private def signedLabel : Option (Direction × Bool) → PauliLabel 2
  | none => 0
  | some (u, s) => if s then -logicalLabel u else logicalLabel u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem signed_injective :
    ∀ a b : Option (Direction × Bool), signedLabel a = signedLabel b → a = b := by
  decide +kernel

private noncomputable def directionEquiv : Option (Direction × Bool) ≃ PauliLabel 2 :=
  Equiv.ofBijective signedLabel ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨signed_injective, by norm_num [Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      ZMod.card]⟩)

private theorem direction_equiv_false (u : Direction) :
    directionEquiv (some (u, false)) = logicalLabel u := rfl

private theorem direction_equiv_neg (u : Direction) :
    directionEquiv (some (u, true)) = -directionEquiv (some (u, false)) := rfl

theorem logicalLabel_ne_zero (u : Direction) : logicalLabel u ≠ 0 := by
  intro h
  have he : directionEquiv (some (u,false)) = directionEquiv none := h
  exact Option.some_ne_none _ (directionEquiv.injective he)

theorem logicalLabel_ne_signed_of_ne {u v : Direction} (h : u ≠ v) :
    logicalLabel u ≠ logicalLabel v ∧ logicalLabel u ≠ -logicalLabel v := by
  constructor
  · intro he
    have hh : directionEquiv (some (u,false)) = directionEquiv (some (v,false)) := he
    exact h (congrArg Prod.fst (Option.some.inj (directionEquiv.injective hh)))
  · intro he
    have hh : (some (u,false) : Option (Direction × Bool)) = some (v,true) :=
      directionEquiv.injective he
    cases hh

set_option maxHeartbeats 0 in
theorem commute_of_code : ∀ v u : Direction,
    commutes v u = true ↔ commutation (logicalLabel u) (logicalLabel v) = 0 := by
  decide +kernel

/-- The squared Weyl expectation of a chosen projective direction. -/
noncomputable def weight (ζ : ℂ) (ψ : StateVector 2 3) (u : Direction) : ℝ :=
  ‖expectation ψ (weylMatrix ζ (logicalLabel u))‖^2

theorem weight_total {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (ψ : StateVector 2 3)
    (hψ : ∑ x : Config 2 3, ‖ψ x‖^2 = 1) :
    ∑ u, weight ζ ψ u = 4 := by
  have h := weyl_projective_total hζ ψ hψ directionEquiv rfl direction_equiv_neg
  simp only [direction_equiv_false, Fintype.card_fun, Fintype.card_fin] at h
  norm_num at h
  exact h

theorem weight_dephasing {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (ψ : StateVector 2 3)
    (hψ : ∑ x : Config 2 3, ‖ψ x‖^2 = 1) (v : Direction) :
    (∑ g with incident g v = true, ∑ u with incident g u = true, weight ζ ψ u) =
      1 + 6*weight ζ ψ v := by
  have h := weyl_projective_dephasing hζ ψ hψ directionEquiv rfl direction_equiv_neg v
  simp only [direction_equiv_false, Fintype.card_fun, Fintype.card_fin, ← commute_of_code] at h
  norm_num at h
  rw [sum_subgroups_through]
  change (∑ u with commutes v u = true, weight ζ ψ u) = 1 + 3*weight ζ ψ v at h
  rw [h]
  ring

/-- The pure logical two-qutrit obstruction once the physical argument
supplies a small direction and the weight cap in each maximal subgroup. -/
theorem no_logical_state {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (ψ : StateVector 2 3)
    (hψ : ∑ x : Config 2 3, ‖ψ x‖^2 = 1) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/425)
    (hhit : ∀ g : Group, ∃ v, incident g v = true ∧ weight ζ ψ v ≤ ε^2)
    (hcap : ∀ g : Group, ∑ v with incident g v = true, weight ζ ψ v ≤ rankNineSubgroupBound ε) :
    False :=
  purity_contradiction_of_hitting _ ε hε₀ hε (weight_total hζ ψ hψ) hhit hcap
    (weight_dephasing hζ ψ hψ)

/-- The squared expectations of projective representatives in a physical sector. -/
noncomputable def physicalWeight {L : Submodule Trit (PauliLabel 11)} (ζ : ℂ)
    (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L) (φ : StateVector 11 3) (v : Direction) : ℝ :=
  ‖expectation φ (weylMatrix ζ (rep (logicalLabel v)).val)‖^2

/-- The two-qutrit purity and dephasing constraints hold on actual physical
cosets of a rank-nine Pauli sector. -/
theorem physical_weight_identities {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hd : Module.finrank Trit L = 9)
    (φ : StateVector 11 3) (hφ : ∑ x : Config 11 3, ‖φ x‖^2 = 1)
    (heigen : ∀ a : L, ∃ c : ℂ,
      weylMatrix ζ a.val *ᵥ (φ : Config 11 3 → ℂ) = c • (φ : Config 11 3 → ℂ))
    (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L)
    (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
    (hE : ∀ a u, (E (a,u)).val = (rep u).val + a.val)
    (hcomm : ∀ u v, commutation (rep u).val (rep v).val = commutation u v) :
    (∑ v, physicalWeight ζ rep φ v) = 4 ∧
    ∀ v, (∑ g with incident g v = true, ∑ u with incident g u = true, physicalWeight ζ rep φ u) =
      1 + 6*physicalWeight ζ rep φ v := by
  classical
  let inst : Fintype L := Fintype.ofFinite L
  let E' : (L × PauliLabel 2) ≃ CentralizingLabel (fun a : L => a.val) := E.trans
    (Equiv.subtypeEquivRight fun u => mem_pauliCentralizer.trans
      ⟨fun h a => h _ a.property, fun h a ha => h ⟨a,ha⟩⟩)
  have hcard : Fintype.card L * Fintype.card (Config 2 3) = Fintype.card (Config 11 3) := by
    rw [Module.card_eq_pow_finrank (K := Trit), hd]
    simp [Config, ZMod.card]
  let p (u : PauliLabel 2) : ℝ := ‖expectation φ (weylMatrix ζ (rep u).val)‖^2
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    rw [map_zero, Submodule.coe_zero, weyl_expectation_identity, hφ]
    norm_num
  have hpneg (u : PauliLabel 2) : p (-u) = p u := by
    simp only [p, map_neg, Submodule.coe_neg, weyl_expectation_norm_neg hζ.pow_eq_one]
  have hdephase (v : PauliLabel 2) :
      3 * (∑ u : PauliLabel 2 with commutation u v = 0, p u) = 9 * (1 + 2*p v) := by
    have h := sector_commuting_expectation_sum hζ φ hφ (fun a : L => a.val)
      (fun u => (rep u).val) heigen E' hE (fun a u w => ?_) hcard v
    · simpa only [p, Fintype.card_fun, Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat] using h
    · rw [show (E' (a,u)).val = (E (a,u)).val from rfl, hE, ← pauliForm_apply, map_add,
        LinearMap.add_apply, pauliForm_apply, pauliForm_apply, hcomm]
      have hz := mem_pauliCentralizer.mp (rep w).property _ a.property
      have hza := pauliForm_isRefl 11 _ _ hz
      rw [pauliForm_apply] at hza
      simp only [hza, add_zero]
  constructor
  · have hn := hdephase 0
    have hn' : (∑ u : PauliLabel 2, p u) = 9 := by
      simp only [commutation, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self,
        sum_const_zero, filter_true, hp0] at hn
      linarith
    rw [sum_over_inverse_pairs directionEquiv rfl direction_equiv_neg p hpneg,
      hp0] at hn'
    simp only [direction_equiv_false] at hn'
    change ∑ v, p (logicalLabel v) = 4
    linarith
  · intro v
    have h := projective_dephasing_of_label_sums directionEquiv rfl direction_equiv_neg p hp0 hpneg 9 hdephase v
    simp only [direction_equiv_false, ← commute_of_code] at h
    rw [sum_subgroups_through]
    change (∑ u with commutes v u = true, p (logicalLabel u)) + 3*p (logicalLabel v) = _
    change _ = 1 + 6*p (logicalLabel v)
    rw [h]
    ring

end AME113Results.RankNine
