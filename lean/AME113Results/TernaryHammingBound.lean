import AME113Results.Pauli
import Mathlib.InformationTheory.Hamming
import Mathlib.FieldTheory.Finiteness

/-! Radius-one sphere packing for actual ternary linear codes. -/
namespace AME113Results.TernaryHammingBound

open Finset
open scoped BigOperators

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Error (I : Type*) := Option (I × {a : Trit // a ≠ 0})

def errorVector : Error I → (I → Trit)
  | none => 0
  | some (i,a) => Pi.single i a.val

theorem error_norm_le_one (e : Error I) : hammingNorm (errorVector e) ≤ 1 := by
  cases e with
  | none => simp [errorVector]
  | some e =>
    obtain ⟨i,a⟩ := e
    have he : (univ.filter fun j => (Pi.single i a.val : I → Trit) j ≠ 0) = {i} := by
      ext j
      by_cases hji : j = i
      · subst j; simp [a.property]
      · simp [hji]
    change (univ.filter fun j => (Pi.single i a.val : I → Trit) j ≠ 0).card ≤ 1
    rw [he,card_singleton]

omit [Fintype I] in
theorem errorVector_injective : Function.Injective (errorVector (I := I)) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      obtain ⟨j,b⟩ := y
      have hz := congrFun h j
      simp only [errorVector,Pi.zero_apply,Pi.single_eq_same] at hz
      exact (b.property hz.symm).elim
  | some x =>
    obtain ⟨i,a⟩ := x
    cases y with
    | none =>
      have hz := congrFun h i
      simp only [errorVector,Pi.zero_apply,Pi.single_eq_same] at hz
      exact (a.property hz).elim
    | some y =>
      obtain ⟨j,b⟩ := y
      by_cases hij : i = j
      · subst j
        have hab : a = b := by
          apply Subtype.ext
          simpa only [errorVector,Pi.single_eq_same] using congrFun h i
        subst b
        rfl
      · have hz := congrFun h i
        simp only [errorVector,Pi.single_eq_same,Pi.single_eq_of_ne hij] at hz
        exact (a.property hz).elim

theorem distance_add_error (v : I → Trit) (e : Error I) :
    hammingDist v (v + errorVector e) ≤ 1 := by
  rw [hammingDist_eq_hammingNorm, neg_add_cancel_left]
  exact error_norm_le_one e

theorem sphere_packing {V : Type*} [Fintype V] (f : V → (I → Trit))
    (hd : ∀ x y, x ≠ y → 3 ≤ hammingDist (f x) (f y)) :
    Fintype.card V * (1 + 2 * Fintype.card I) ≤ 3 ^ Fintype.card I := by
  let g : V × Error I → (I → Trit) := fun x => f x.1 + errorVector x.2
  have hg : Function.Injective g := by
    rintro ⟨x,e⟩ ⟨y,d⟩ h
    have hxy : x = y := by
      by_contra hne
      have htri := hammingDist_triangle (f x) (g (x,e)) (f y)
      have hleft := distance_add_error (f x) e
      have hright := distance_add_error (f y) d
      change f x + errorVector e = f y + errorVector d at h
      have hc : hammingDist (g (x,e)) (f y) =
          hammingDist (f y) (f y + errorVector d) := by
        change hammingDist (f x + errorVector e) (f y) = _
        rw [h,hammingDist_comm]
      rw [hc] at htri
      dsimp [g] at htri
      have hdist := hd x y hne
      omega
    subst y
    have he : e = d := errorVector_injective (add_left_cancel h)
    subst d
    rfl
  have hcard := Fintype.card_le_of_injective g hg
  have hnonzero : Fintype.card {a : Trit // a ≠ 0} = 2 := by decide
  simpa [Fintype.card_prod,Fintype.card_option,hnonzero,ZMod.card,Nat.mul_comm,Nat.add_comm]
    using hcard

theorem linear_sphere_packing {V : Type*} [AddCommGroup V] [Module Trit V]
    [Fintype V] [Module.Finite Trit V] (f : V →ₗ[Trit] (I → Trit))
    (hd : ∀ x, x ≠ 0 → 3 ≤ hammingNorm (f x)) :
    3 ^ Module.finrank Trit V * (1 + 2 * Fintype.card I) ≤ 3 ^ Fintype.card I := by
  have hp := sphere_packing (f := f) (by
    intro x y hxy
    rw [hammingDist_eq_hammingNorm, ← map_neg, ← map_add]
    apply hd (-x+y)
    intro hz
    have he : y = x := by simpa [← add_assoc] using congrArg (x + ·) hz
    exact hxy he.symm)
  rw [Module.card_eq_pow_finrank (K := Trit),ZMod.card] at hp
  exact hp

theorem no_two_redundancy {V : Type*} [AddCommGroup V] [Module Trit V]
    [Fintype V] [Module.Finite Trit V] (f : V →ₗ[Trit] (I → Trit))
    (hd : ∀ x, x ≠ 0 → 3 ≤ hammingNorm (f x))
    (hsize : Fintype.card I = Module.finrank Trit V + 2) :
    Module.finrank Trit V ≤ 2 := by
  have hp := linear_sphere_packing f hd
  rw [hsize,pow_add] at hp
  have hpos : 0 < 3 ^ Module.finrank Trit V := pow_pos (by decide) _
  norm_num at hp
  nlinarith

end
end AME113Results.TernaryHammingBound
