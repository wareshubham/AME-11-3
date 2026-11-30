import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-!
# Minimal projections of a finite-dimensional commutative C-star algebra

Finite-dimensionality makes the character space finite.  The Gelfand transform
then pulls back its singleton indicators to orthogonal projections that sum
to the unit and span the algebra.
-/

namespace AME113Results.ParentFiniteSectors

open scoped BigOperators
open WeakDual

noncomputable section

variable (A : Type*) [CommCStarAlgebra A] [FiniteDimensional ℂ A]

instance finiteCharacterSpace : Finite (characterSpace ℂ A) := by
  apply Finite.of_injective (CharacterSpace.toAlgHom (𝕜 := ℂ) (A := A))
  intro φ χ h
  apply CharacterSpace.ext
  intro a
  exact congrArg (fun f : A →ₐ[ℂ] ℂ => f a) h

instance fintypeCharacterSpace : Fintype (characterSpace ℂ A) := Fintype.ofFinite _

local instance : DecidableEq (characterSpace ℂ A) := Classical.decEq _

/-- A singleton indicator on the finite character space. -/
def singletonFunction (χ : characterSpace ℂ A) : C(characterSpace ℂ A, ℂ) :=
  ⟨fun φ => if φ = χ then 1 else 0, continuous_of_discreteTopology⟩

@[simp] theorem singletonFunction_apply (χ φ : characterSpace ℂ A) :
    singletonFunction A χ φ = if φ = χ then 1 else 0 := rfl

/-- The minimal projection singled out by one character. -/
def sectorProjection (χ : characterSpace ℂ A) : A :=
  (gelfandStarTransform A).symm (singletonFunction A χ)

@[simp] theorem gelfand_sectorProjection (χ : characterSpace ℂ A) :
    gelfandTransform ℂ A (sectorProjection A χ) = singletonFunction A χ :=
  (gelfandStarTransform A).apply_symm_apply _

theorem sectorProjection_idempotent (χ : characterSpace ℂ A) :
    sectorProjection A χ * sectorProjection A χ = sectorProjection A χ := by
  apply (gelfandTransform_isometry A).injective
  rw [map_mul, gelfand_sectorProjection]
  ext φ
  by_cases h : φ = χ <;> simp [h]

theorem sectorProjection_selfAdjoint (χ : characterSpace ℂ A) :
    star (sectorProjection A χ) = sectorProjection A χ := by
  apply (gelfandTransform_isometry A).injective
  rw [gelfandTransform_map_star, gelfand_sectorProjection]
  ext φ
  by_cases h : φ = χ <;> simp [h]

theorem sectorProjection_isStarProjection (χ : characterSpace ℂ A) :
    IsStarProjection (sectorProjection A χ) :=
  ⟨sectorProjection_idempotent A χ, sectorProjection_selfAdjoint A χ⟩

theorem sectorProjection_ne_zero (χ : characterSpace ℂ A) : sectorProjection A χ ≠ 0 := by
  intro h
  have he := congrArg (fun a => gelfandTransform ℂ A a χ) h
  simp at he

theorem sectorProjection_mul_eq_zero {χ φ : characterSpace ℂ A} (h : χ ≠ φ) :
    sectorProjection A χ * sectorProjection A φ = 0 := by
  apply (gelfandTransform_isometry A).injective
  rw [map_mul, map_zero, gelfand_sectorProjection, gelfand_sectorProjection]
  ext ξ
  by_cases hξ : ξ = χ
  · subst ξ
    simp [h]
  · simp [hξ]

theorem sum_sectorProjection : ∑ χ : characterSpace ℂ A, sectorProjection A χ = 1 := by
  apply (gelfandTransform_isometry A).injective
  rw [map_sum, map_one]
  simp only [gelfand_sectorProjection]
  ext φ
  simp

/-- Every algebra element has its exact expansion in the minimal projections. -/
theorem sector_expansion (a : A) :
    a = ∑ χ : characterSpace ℂ A, χ a • sectorProjection A χ := by
  apply (gelfandTransform_isometry A).injective
  rw [map_sum]
  simp only [map_smul, gelfand_sectorProjection]
  ext φ
  simp [gelfandTransform]

end

end AME113Results.ParentFiniteSectors
