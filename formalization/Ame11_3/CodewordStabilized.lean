import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Set.Defs

namespace Ame11_3

/-- Ternary eigencharacter labels of a maximal commuting group. -/
abbrev CharacterLabels (m : ℕ) := Fin m → Fin 3

/-- Replace the third label by the affine completion of the first two. -/
def affineReplacement {m : ℕ} (p : Fin 3 → CharacterLabels m) (k : Fin 3) :
    CharacterLabels m :=
  fun i => p 0 i + k * (p 1 i - p 0 i)

private theorem ternary_difference : ∀ i j : Fin 3, i ≠ j → ∀ a b : Fin 3,
    (a + j * (b - a)) - (a + i * (b - a)) = if j - i = 1 then b - a else a - b := by
  decide

/-- The new pair differences are among the two differences already present
between the first two labels. -/
theorem affineReplacement_difference {m : ℕ} (p : Fin 3 → CharacterLabels m)
    {i j : Fin 3} (hne : i ≠ j) :
    affineReplacement p j - affineReplacement p i =
      if j - i = 1 then p 1 - p 0 else p 0 - p 1 := by
  funext k
  by_cases h : j - i = 1
  · simpa only [affineReplacement, Pi.sub_apply, if_pos h] using
      ternary_difference i j hne (p 0 k) (p 1 k)
  · simpa only [affineReplacement, Pi.sub_apply, if_neg h] using
      ternary_difference i j hne (p 0 k) (p 1 k)

/-- Completing the line preserves avoidance of forbidden differences. -/
theorem affineReplacement_avoids {m : ℕ} (p : Fin 3 → CharacterLabels m)
    (bad : Set (CharacterLabels m))
    (hp : ∀ i j : Fin 3, i ≠ j → p j - p i ∉ bad)
    (i j : Fin 3) (hne : i ≠ j) :
    affineReplacement p j - affineReplacement p i ∉ bad := by
  rw [affineReplacement_difference p hne]
  split
  · exact hp 0 1 (by decide)
  · exact hp 1 0 (by decide)

/-- An additive character that distinguishes the first two labels still
distinguishes every label of the replacement line. -/
theorem affineReplacement_character_injective {m : ℕ} (p : Fin 3 → CharacterLabels m)
    (character : CharacterLabels m →+ Fin 3) (h : character (p 0) ≠ character (p 1)) :
    Function.Injective (character ∘ affineReplacement p) := by
  intro i j he
  change character (affineReplacement p i) = character (affineReplacement p j) at he
  by_contra hne
  have hz : character (affineReplacement p j - affineReplacement p i) = 0 := by
    rw [map_sub, he, sub_self]
  rw [affineReplacement_difference p hne] at hz
  split at hz
  · rw [map_sub] at hz
    exact h (sub_eq_zero.mp hz).symm
  · rw [map_sub] at hz
    exact h (sub_eq_zero.mp hz)

/-- The replacement contains three distinct labels if the first two are distinct. -/
theorem affineReplacement_injective {m : ℕ} (p : Fin 3 → CharacterLabels m)
    (h : p 0 ≠ p 1) : Function.Injective (affineReplacement p) := by
  intro i j he
  by_contra hne
  have hz : affineReplacement p j - affineReplacement p i = 0 := sub_eq_zero.mpr he.symm
  rw [affineReplacement_difference p hne] at hz
  split at hz
  · exact h (sub_eq_zero.mp hz).symm
  · exact h (sub_eq_zero.mp hz)

end Ame11_3
