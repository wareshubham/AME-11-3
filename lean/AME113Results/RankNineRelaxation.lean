import AME113Results.RankNineGeometry
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

namespace AME113Results.RankNine

open Finset
open scoped BigOperators

/-- The twelve directions of a rational witness for the dephasing relaxation. -/
def dephasingWitnessSupport : Finset Direction :=
  {5, 8, 11, 19, 20, 21, 24, 26, 28, 31, 35, 39}

def dephasingWitness (v : Direction) : ℚ :=
  if v ∈ dephasingWitnessSupport then 1/3 else 0

set_option maxHeartbeats 0 in
theorem dephasing_witness_exact :
    (∀ v, 0 ≤ dephasingWitness v ∧ dephasingWitness v ≤ 1) ∧
    (∑ v, dephasingWitness v) = 4 ∧
    (∀ v, (∑ u with commutes v u = true, dephasingWitness u) = 1 + 3*dephasingWitness v) ∧
    (∀ g : Group, ∃ v, incident g v = true ∧ dephasingWitness v = 0) ∧
    (∃ g : Group, (∑ v with incident g v = true, dephasingWitness v) = 1) := by
  decide +kernel

/-- Dephasing, total weight four, and one zero in every subgroup are
jointly feasible as real constraints. The witness exceeds the quantum
subgroup weight cap. -/
theorem dephasing_relaxation_feasible :
    ∃ p : Direction → ℝ,
      (∀ v, 0 ≤ p v ∧ p v ≤ 1) ∧
      (∑ v, p v) = 4 ∧
      (∀ v, (∑ g with incident g v = true, ∑ u with incident g u = true, p u) = 1 + 6*p v) ∧
      (∀ g : Group, ∃ v, incident g v = true ∧ p v = 0) ∧
      (∃ g : Group, (∑ v with incident g v = true, p v) = 1) := by
  obtain ⟨hw, hsum, hdephase, hhit, hgt⟩ := dephasing_witness_exact
  let p (v : Direction) : ℝ := dephasingWitness v
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [p]
  · intro v
    exact ⟨by exact_mod_cast (hw v).1, by exact_mod_cast (hw v).2⟩
  · exact_mod_cast hsum
  · intro v
    rw [sum_subgroups_through]
    have h : (∑ u with commutes v u = true, p u) = 1 + 3*p v := by
      dsimp only [p]
      exact_mod_cast hdephase v
    rw [h]
    ring
  · intro g
    obtain ⟨v, hi, hp⟩ := hhit g
    exact ⟨v, hi, by exact_mod_cast hp⟩
  · obtain ⟨g, hg⟩ := hgt
    exact ⟨g, by exact_mod_cast hg⟩

end AME113Results.RankNine
