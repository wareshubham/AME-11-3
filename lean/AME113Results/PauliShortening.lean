import AME113Results.ParentWeylSupport
import AME113Results.FourierRobustDensity
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual shortenings of a ternary Pauli label space. All ranks and support
counts are computed from the subspace itself. -/

namespace AME113Results.PauliShortening

open Finset ParentWeylSupport FourierRobustDensity
open scoped BigOperators

noncomputable section

variable {n : ℕ}

def shortened (L : Submodule Trit (PauliLabel n)) (S : Finset (Fin n)) :
    Submodule Trit (PauliLabel n) where
  carrier := {u | u ∈ L ∧ ∀ i ∉ S, u i = 0}
  zero_mem' := ⟨L.zero_mem, by simp⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨L.add_mem hu.1 hv.1, fun i hi => by simp [hu.2 i hi,hv.2 i hi]⟩
  smul_mem' := by
    intro c u hu
    exact ⟨L.smul_mem c hu.1, fun i hi => by simp [hu.2 i hi]⟩

@[simp] theorem mem_shortened (L : Submodule Trit (PauliLabel n)) (S : Finset (Fin n))
    (u : PauliLabel n) : u ∈ shortened L S ↔ u ∈ L ∧ ∀ i ∉ S, u i = 0 := Iff.rfl

theorem support_subset_iff (u : PauliLabel n) (S : Finset (Fin n)) :
    labelSupport u ⊆ S ↔ ∀ i ∉ S, u i = 0 := by
  classical
  constructor
  · intro h i hi
    by_contra hz
    exact hi (h (mem_filter.mpr ⟨mem_univ _,hz⟩))
  · intro h i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (h i hn)

@[simp] theorem shortened_univ (L : Submodule Trit (PauliLabel n)) :
    shortened L univ = L := by
  ext u
  simp

@[simp] theorem shortened_empty (L : Submodule Trit (PauliLabel n)) :
    shortened L ∅ = ⊥ := by
  ext u
  constructor
  · intro hu
    change u = 0
    funext i
    exact hu.2 i (by simp)
  · intro hu
    rw [Submodule.mem_bot] at hu
    subst u
    exact (shortened L ∅).zero_mem

theorem shortened_le (L : Submodule Trit (PauliLabel n)) (S : Finset (Fin n)) :
    shortened L S ≤ L := fun _ h => h.1

theorem shortened_mono (L : Submodule Trit (PauliLabel n)) {S T : Finset (Fin n)}
    (hST : S ⊆ T) : shortened L S ≤ shortened L T := by
  intro u hu
  exact ⟨hu.1, fun i hi => hu.2 i (fun h => hi (hST h))⟩

@[simp] theorem shortened_shortened (L : Submodule Trit (PauliLabel n))
    (S T : Finset (Fin n)) : shortened (shortened L S) T = shortened L (S ∩ T) := by
  classical
  ext u
  simp only [mem_shortened, mem_inter, not_and_or]
  constructor
  · rintro ⟨⟨hu,hS⟩,hT⟩
    refine ⟨hu,fun i hi => ?_⟩
    rcases hi with hi | hi
    · exact hS i hi
    · exact hT i hi
  · rintro ⟨hu,h⟩
    exact ⟨⟨hu,fun i hi => h i (Or.inl hi)⟩,fun i hi => h i (Or.inr hi)⟩

def coordinate (L : Submodule Trit (PauliLabel n)) (i : Fin n) : L →ₗ[Trit] Trit × Trit where
  toFun u := u.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinateRank (L : Submodule Trit (PauliLabel n)) (i : Fin n) : ℕ :=
  Module.finrank Trit (LinearMap.range (coordinate L i))

theorem coordinateRank_le_two (L : Submodule Trit (PauliLabel n)) (i : Fin n) :
    coordinateRank L i ≤ 2 := by
  have h := Submodule.finrank_le (LinearMap.range (coordinate L i))
  simpa [coordinateRank, Module.finrank_prod] using h

def eraseEquivKernel (L : Submodule Trit (PauliLabel n)) (S : Finset (Fin n))
    (i : Fin n) : shortened L (S.erase i) ≃ₗ[Trit]
      LinearMap.ker (coordinate (shortened L S) i) where
  toFun u := ⟨⟨u.val, ⟨u.property.1, fun j hj =>
    u.property.2 j (by simp [hj])⟩⟩, u.property.2 i (by simp)⟩
  invFun u := ⟨u.val.val, ⟨u.val.property.1, by
    intro j hj
    by_cases hji : j = i
    · subst j
      exact u.property
    · exact u.val.property.2 j (by simpa [hji] using hj)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_erase (L : Submodule Trit (PauliLabel n)) (S : Finset (Fin n)) (i : Fin n) :
    coordinateRank (shortened L S) i + Module.finrank Trit (shortened L (S.erase i)) =
      Module.finrank Trit (shortened L S) := by
  rw [(eraseEquivKernel L S i).finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker (coordinate (shortened L S) i)

end
end AME113Results.PauliShortening
