import AME113Results.ProjectivePauli
import AME113Results.RankNineGeometry

namespace AME113Results.RankNine

open Finset OpenQuantumProblem35
open scoped BigOperators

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

set_option maxHeartbeats 0 in
private theorem commute_of_code : ∀ v u : Direction,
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

end AME113Results.RankNine
