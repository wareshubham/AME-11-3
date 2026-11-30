import AME113Results.Pauli
import Mathlib.Tactic

/-!
# Ternary Latin arrays are affine

This gives the exact combinatorial conclusion used after quantum Latin-array
rounding.  The proof works in every finite number of coordinates.  Each
one-coordinate section being injective is the sole Latin-array hypothesis.
-/

namespace AME113Results.TernaryLatinAffine

open Finset Function
open scoped BigOperators

theorem injective_ternary_affine :
    ∀ f : Trit → Trit, Function.Injective f →
      ∀ a : Trit, f a = f 0 + a * (f 1 - f 0) := by
  decide +kernel

/-- Every Latin square of order three satisfies the rectangle identity. -/
theorem latin_square_affine (f : Trit → Trit → Trit)
    (hrow : ∀ a, Function.Injective (f a))
    (hcol : ∀ b, Function.Injective (fun a => f a b))
    (a b : Trit) : f a b = f a 0 + f 0 b - f 0 0 := by
  have hr (a b : Trit) := injective_ternary_affine (f a) (hrow a) b
  have hs (r s : Trit) : f r 1-f r 0 = f s 1-f s 0 := by
    by_contra hn
    have hd : (f r 1-f r 0) - (f s 1-f s 0) ≠ 0 := sub_ne_zero.mpr hn
    let c := (f s 0-f r 0) / ((f r 1-f r 0) - (f s 1-f s 0))
    have hc : c*((f r 1-f r 0) - (f s 1-f s 0)) = f s 0-f r 0 :=
      div_mul_cancel₀ _ hd
    have he : f r c = f s c := by
      rw [hr r c, hr s c]
      linear_combination hc
    exact hn (congrArg (fun t => f t 1-f t 0) (hcol c he))
  rw [hr a b, hr 0 b, hs a 0]
  ring

variable {I : Type*} [DecidableEq I]

def IsLatin (f : (I → Trit) → Trit) : Prop :=
  ∀ x i, Function.Injective (fun a => f (Function.update x i a))

def slope (f : (I → Trit) → Trit) (x : I → Trit) (i : I) : Trit :=
  f (Function.update x i 1) - f (Function.update x i 0)

theorem section_affine (f : (I → Trit) → Trit) (hf : IsLatin f)
    (x : I → Trit) (i : I) (a : Trit) :
    f (Function.update x i a) = f (Function.update x i 0) + a * slope f x i :=
  injective_ternary_affine _ (hf x i) a

theorem slope_ne_zero (f : (I → Trit) → Trit) (hf : IsLatin f)
    (x : I → Trit) (i : I) : slope f x i ≠ 0 := by
  intro h
  have he : f (Function.update x i 1) = f (Function.update x i 0) := sub_eq_zero.mp h
  have hz : (1 : Trit) = 0 := hf x i he
  exact one_ne_zero hz

/-- The slope in one coordinate does not change when another coordinate changes. -/
theorem slope_update (f : (I → Trit) → Trit) (hf : IsLatin f)
    (x : I → Trit) (i j : I) (b : Trit) :
    slope f (Function.update x j b) i = slope f x i := by
  by_cases hij : i = j
  · subst j
    simp [slope]
  · let F : Trit → Trit → Trit := fun a b =>
      f (Function.update (Function.update x i a) j b)
    have hr (a : Trit) : Function.Injective (F a) := hf (Function.update x i a) j
    have hc (b : Trit) : Function.Injective (fun a => F a b) := by
      simpa only [F, Function.update_comm hij] using hf (Function.update x j b) i
    have h₁ := latin_square_affine F hr hc 1 b
    have h₀ := latin_square_affine F hr hc 0 b
    have hx₁ := latin_square_affine F hr hc 1 (x j)
    have hx₀ := latin_square_affine F hr hc 0 (x j)
    have he : F 1 b - F 0 b = F 1 (x j) - F 0 (x j) := by
      linear_combination h₁ - h₀ - hx₁ + hx₀
    have hx (a : Trit) : Function.update (Function.update x i a) j (x j) =
        Function.update x i a := by
      apply Function.update_eq_self_iff.mpr
      simp [Ne.symm hij]
    simpa only [F, hx, slope, Function.update_comm (Ne.symm hij)] using he

/-- Retain the selected coordinates and set all others to zero. -/
def mask (s : Finset I) (x : I → Trit) : I → Trit :=
  fun i => if i ∈ s then x i else 0

@[simp] theorem mask_empty (x : I → Trit) : mask ∅ x = 0 := by
  funext i
  simp [mask]

@[simp] theorem mask_univ [Fintype I] (x : I → Trit) : mask univ x = x := by
  funext i
  simp [mask]

theorem mask_insert (s : Finset I) (x : I → Trit) (i : I) :
    mask (insert i s) x = Function.update (mask s x) i (x i) := by
  funext j
  by_cases h : j = i <;> simp [mask, h]

variable [Fintype I]

/-- Coordinate-update invariance is genuine global constancy on a finite cube. -/
theorem constant_of_update_invariant {A : Type*} (g : (I → Trit) → A)
    (hg : ∀ x i a, g (Function.update x i a) = g x) (x : I → Trit) : g x = g 0 := by
  have h (s : Finset I) : g (mask s x) = g 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [mask_insert, hg, ih]
  simpa only [mask_univ] using h univ

theorem slope_constant (f : (I → Trit) → Trit) (hf : IsLatin f)
    (x : I → Trit) (i : I) : slope f x i = slope f 0 i :=
  constant_of_update_invariant (fun x => slope f x i)
    (fun x j b => slope_update f hf x i j b) x

/-- A ternary Latin array is a single affine parity equation, with a nonzero
coefficient at every site. -/
theorem latin_affine (f : (I → Trit) → Trit) (hf : IsLatin f) :
    ∃ a : I → Trit, (∀ i, a i ≠ 0) ∧
      ∀ x, f x = f 0 + ∑ i, a i * x i := by
  refine ⟨fun i => slope f 0 i, fun i => slope_ne_zero f hf 0 i, ?_⟩
  intro x
  have h (s : Finset I) : f (mask s x) = f 0 + ∑ i ∈ s, slope f 0 i * x i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hz : Function.update (mask s x) i 0 = mask s x := by
        apply Function.update_eq_self_iff.mpr
        simp [mask, hi]
      rw [mask_insert, section_affine f hf, hz, slope_constant f hf, ih,
        sum_insert hi]
      ring
  simpa only [mask_univ] using h univ

end AME113Results.TernaryLatinAffine
