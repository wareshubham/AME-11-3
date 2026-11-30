import AME113Results.PauliCoordinateRank
import AME113Results.TernaryHammingBound

/-! The refined bound on rank-one coordinates follows from ternary
radius-one sphere packing, applied to an actual coordinate projection. -/

namespace AME113Results.PauliShortening

open Finset FourierRobustDensity ParentWeylSupport
open scoped BigOperators

noncomputable section
variable {n : ℕ}

def RankCapped (L : Submodule Trit (PauliLabel n)) : Prop :=
  ∀ S : Finset (Fin n), Module.finrank Trit (shortened L S) ≤ rankCap S.card

theorem shortened_small_eq_bot {L : Submodule Trit (PauliLabel n)} (hL : RankCapped L)
    (S : Finset (Fin n)) (hS : S.card ≤ 5) : shortened L S = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  have h := hL S
  have hz : rankCap S.card = 0 := by unfold rankCap; omega
  omega

def rankOneCoordinates (L : Submodule Trit (PauliLabel n)) (S : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact S.filter fun i => coordinateRank (shortened L S) i = 1

def oneCoordinateEquiv (K : Submodule Trit (PauliLabel n)) (i : Fin n)
    (hi : coordinateRank K i = 1) : LinearMap.range (coordinate K i) ≃ₗ[Trit] Trit :=
  LinearEquiv.ofFinrankEq _ _ (by simpa [coordinateRank] using hi)

def oneCoordinateMap (L : Submodule Trit (PauliLabel n)) (S J : Finset (Fin n))
    (hJ : ∀ i ∈ J, coordinateRank (shortened L S) i = 1) :
    shortened L S →ₗ[Trit] (J → Trit) :=
  LinearMap.pi fun i => (oneCoordinateEquiv (shortened L S) i.val (hJ i.val i.property)).toLinearMap.comp
    (coordinate (shortened L S) i.val).rangeRestrict

theorem oneCoordinateMap_eq_zero (L : Submodule Trit (PauliLabel n)) (S J : Finset (Fin n))
    (hJ : ∀ i ∈ J, coordinateRank (shortened L S) i = 1)
    (u : shortened L S) (i : J) :
    oneCoordinateMap L S J hJ u i = 0 ↔ u.val i.val = 0 := by
  change oneCoordinateEquiv (shortened L S) i.val (hJ i.val i.property)
    ((coordinate (shortened L S) i.val).rangeRestrict u) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact Subtype.ext_iff

theorem oneCoordinateMap_hamming (L : Submodule Trit (PauliLabel n)) (S J : Finset (Fin n))
    (hJ : ∀ i ∈ J, coordinateRank (shortened L S) i = 1) (u : shortened L S) :
    hammingNorm (oneCoordinateMap L S J hJ u) = (J.filter fun i => u.val i ≠ 0).card := by
  classical
  unfold hammingNorm
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_filter.mpr ⟨i.property, fun hz =>
      (mem_filter.mp hi).2 ((oneCoordinateMap_eq_zero L S J hJ u i).mpr hz)⟩
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro i hi
    refine ⟨⟨i,(mem_filter.mp hi).1⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro hz
    exact (mem_filter.mp hi).2 ((oneCoordinateMap_eq_zero L S J hJ u _).mp hz)

theorem rank_one_mds_cap {L : Submodule Trit (PauliLabel n)} (hL : RankCapped L)
    (S : Finset (Fin n)) (hsize : S.card - Module.finrank Trit (shortened L S) = 5)
    (hr : 3 ≤ Module.finrank Trit (shortened L S)) :
    (rankOneCoordinates L S).card ≤ Module.finrank Trit (shortened L S) + 1 := by
  classical
  by_contra hm
  let r := Module.finrank Trit (shortened L S)
  obtain ⟨J,hJ,hJcard⟩ := exists_subset_card_eq (show r+2 ≤ (rankOneCoordinates L S).card by omega)
  have hJS : J ⊆ S := fun i hi => (mem_filter.mp (hJ hi)).1
  have hJone : ∀ i ∈ J, coordinateRank (shortened L S) i = 1 :=
    fun i hi => (mem_filter.mp (hJ hi)).2
  let f := oneCoordinateMap L S J hJone
  have hd (u : shortened L S) (hu : u ≠ 0) : 3 ≤ hammingNorm (f u) := by
    by_contra hwt
    dsimp [f] at hwt
    have hwt' : (J.filter fun i => u.val i ≠ 0).card ≤ 2 := by
      rw [← oneCoordinateMap_hamming L S J hJone u]
      omega
    let Z := J.filter fun i => u.val i = 0
    have hZJ : Z ⊆ J := filter_subset _ _
    have hZS : Z ⊆ S := hZJ.trans hJS
    have hZcard : Z.card + (J.filter fun i => u.val i ≠ 0).card = J.card := by
      exact card_filter_add_card_filter_not (s := J) (fun i => u.val i = 0)
    have hsmall : (S \ Z).card ≤ 5 := by
      rw [card_sdiff_of_subset hZS]
      dsimp [r] at hJcard
      omega
    have humem : u.val ∈ shortened L (S \ Z) := by
      refine ⟨u.property.1,?_⟩
      intro i hi
      by_cases hiS : i ∈ S
      · have hiZ : i ∈ Z := by simpa [hiS] using hi
        exact (mem_filter.mp hiZ).2
      · exact u.property.2 i hiS
    rw [shortened_small_eq_bot hL (S \ Z) hsmall] at humem
    have huval : u.val = 0 := humem
    exact hu (Subtype.ext huval)
  have hbound := TernaryHammingBound.no_two_redundancy f hd (by simpa using hJcard)
  omega

end
end AME113Results.PauliShortening
