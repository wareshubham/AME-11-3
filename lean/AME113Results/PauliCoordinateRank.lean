import AME113Results.PauliShortening

namespace AME113Results.PauliShortening

open Finset
open scoped BigOperators

noncomputable section
variable {n : ℕ}

theorem coordinateRank_mono {K L : Submodule Trit (PauliLabel n)} (hKL : K ≤ L)
    (i : Fin n) : coordinateRank K i ≤ coordinateRank L i := by
  apply Submodule.finrank_mono
  rintro z ⟨u,rfl⟩
  exact ⟨⟨u.val,hKL u.property⟩,rfl⟩

theorem coordinateRank_eq_zero_iff (L : Submodule Trit (PauliLabel n)) (i : Fin n) :
    coordinateRank L i = 0 ↔ ∀ u ∈ L, u i = 0 := by
  rw [coordinateRank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h u hu
    exact DFunLike.congr_fun h ⟨u,hu⟩
  · intro h
    apply LinearMap.ext
    intro u
    exact h u.val u.property

def coordinatesToImages (L : Submodule Trit (PauliLabel n)) (J : Finset (Fin n)) :
    L →ₗ[Trit] (∀ i : J, LinearMap.range (coordinate L i.val)) :=
  LinearMap.pi fun i => (coordinate L i.val).rangeRestrict

def sdiffEquivKernel (L : Submodule Trit (PauliLabel n)) (S J : Finset (Fin n)) :
    shortened L (S \ J) ≃ₗ[Trit]
      LinearMap.ker (coordinatesToImages (shortened L S) J) where
  toFun u := ⟨⟨u.val,⟨u.property.1,fun i hi => u.property.2 i (by simp [hi])⟩⟩,by
    apply funext
    intro i
    apply Subtype.ext
    exact u.property.2 i.val (by simp [i.property])⟩
  invFun u := ⟨u.val.val,⟨u.val.property.1,by
    intro i hi
    by_cases hiJ : i ∈ J
    · have h := congrFun (LinearMap.mem_ker.mp u.property) ⟨i,hiJ⟩
      exact congrArg Subtype.val h
    · exact u.val.property.2 i (by simpa [hiJ] using hi)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_drop_le_sum (L : Submodule Trit (PauliLabel n)) (S J : Finset (Fin n)) :
    Module.finrank Trit (shortened L S) ≤
      (∑ i : J, coordinateRank (shortened L S) i.val) +
      Module.finrank Trit (shortened L (S \ J)) := by
  let f := coordinatesToImages (shortened L S) J
  have he := LinearMap.finrank_range_add_finrank_ker f
  have hd := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_pi_fintype] at hd
  rw [(sdiffEquivKernel L S J).finrank_eq]
  exact he.symm.trans_le (Nat.add_le_add_right hd _)

theorem rank_drop_le_card (L : Submodule Trit (PauliLabel n)) (S J : Finset (Fin n))
    (hJ : ∀ i ∈ J, coordinateRank (shortened L S) i ≤ 1) :
    Module.finrank Trit (shortened L S) ≤ J.card +
      Module.finrank Trit (shortened L (S \ J)) := by
  apply (rank_drop_le_sum L S J).trans
  apply Nat.add_le_add_right
  calc
    (∑ i : J, coordinateRank (shortened L S) i.val) ≤ ∑ _i : J, 1 :=
      sum_le_sum fun i _ => hJ i.val i.property
    _ = J.card := by simp

end
end AME113Results.PauliShortening
