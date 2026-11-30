import AME113Results.ASMixedSwap
import AME113Results.ParentSwapPositivity
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Data.ZMod.Basic

/-! Physical partial swaps and the positivity of every shadow sign sum. -/

namespace AME113Results.ParentSwapPhysical

open OpenQuantumProblem35 Finset
open symmDiff
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

abbrev TwoCopies (I : Type*) (d : ℕ) := (I → Fin d) × (I → Fin d)

omit [Fintype I] in
theorem swapConfig_twice (S : Finset I) (x y : I → Fin d) :
    AS.swapConfig S (AS.swapConfig S x y) (AS.swapConfig S y x) = x := by
  funext i
  by_cases hi : i ∈ S <;> simp [AS.swapConfig, hi]

/-- The permutation that exchanges exactly the selected physical subsystems. -/
def swapEquiv (S : Finset I) : Equiv.Perm (TwoCopies I d) where
  toFun p := (AS.swapConfig S p.1 p.2, AS.swapConfig S p.2 p.1)
  invFun p := (AS.swapConfig S p.1 p.2, AS.swapConfig S p.2 p.1)
  left_inv p := by simp [swapConfig_twice]
  right_inv p := by simp [swapConfig_twice]

omit [Fintype I] in
@[simp] theorem swapEquiv_apply (S : Finset I) (p : TwoCopies I d) :
    swapEquiv S p = (AS.swapConfig S p.1 p.2, AS.swapConfig S p.2 p.1) := rfl

omit [Fintype I] in
@[simp] theorem swapEquiv_inv (S : Finset I) :
    (swapEquiv (d := d) S)⁻¹ = swapEquiv S := rfl

omit [Fintype I] in
theorem swapEquiv_mul (S T : Finset I) :
    swapEquiv (d := d) S * swapEquiv T = swapEquiv (S ∆ T) := by
  apply Equiv.ext
  intro p
  apply Prod.ext <;> funext i <;>
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      simp [Equiv.Perm.mul_apply, AS.swapConfig, Finset.mem_symmDiff, hS, hT]

/-- The actual matrix of the subsystem exchange. -/
def swapMatrix (S : Finset I) : Matrix (TwoCopies I d) (TwoCopies I d) ℂ :=
  (swapEquiv S).permMatrix ℂ

theorem swapMatrix_hermitian (S : Finset I) : (swapMatrix (d := d) S)ᴴ = swapMatrix S := by
  simp [swapMatrix, Matrix.conjTranspose_permMatrix]

theorem swapMatrix_mul (S T : Finset I) :
    swapMatrix (d := d) S * swapMatrix T = swapMatrix (S ∆ T) := by
  simp only [swapMatrix, ← Matrix.permMatrix_mul, swapEquiv_mul]
  rw [symmDiff_comm]

theorem swapMatrix_quadratic (S : Finset I) (v w : (I → Fin d) → ℂ) :
    star (fun p : TwoCopies I d => v p.1 * w p.2) ⬝ᵥ
        (swapMatrix S *ᵥ (fun p => v p.1 * w p.2)) =
      AS.swapExpectation S v w := by
  rw [swapMatrix, Matrix.permMatrix_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, Function.comp_apply, Pi.star_apply,
    star_mul, swapEquiv_apply, AS.swapExpectation]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

/-- Binary masks as a finite group, so averaging is a genuine group average. -/
abbrev MaskGroup (I : Type*) := Multiplicative (I → ZMod 2)

def maskSet (g : MaskGroup I) : Finset I :=
  univ.filter (fun i => Multiplicative.toAdd g i = 1)

theorem maskSet_mul (g h : MaskGroup I) : maskSet (g * h) = maskSet g ∆ maskSet h := by
  ext i
  simp only [maskSet, mem_filter, mem_univ, true_and, toAdd_mul,
    Pi.add_apply, mem_symmDiff]
  have hbit : ∀ a b : ZMod 2,
      a + b = 1 ↔ (a = 1 ∧ ¬b = 1) ∨ (b = 1 ∧ ¬a = 1) := by decide
  exact hbit _ _

/-- Every subsystem is represented by exactly one binary mask. -/
def maskEquiv : MaskGroup I ≃ Finset I where
  toFun := maskSet
  invFun S := Multiplicative.ofAdd (fun i => if i ∈ S then 1 else 0)
  left_inv g := by
    apply Multiplicative.toAdd.injective
    funext i
    change (if i ∈ maskSet g then (1 : ZMod 2) else 0) = Multiplicative.toAdd g i
    simp only [maskSet, mem_filter, mem_univ, true_and]
    have hbit : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
    exact hbit _
  right_inv S := by
    ext i
    by_cases hi : i ∈ S <;> simp [maskSet, hi]

/-- The real sign character specifying which local swaps are antisymmetric. -/
def maskSign (J : Finset I) (g : MaskGroup I) : ℂ :=
  ∏ i ∈ J, if Multiplicative.toAdd g i = 1 then -1 else 1

omit [Fintype I] [DecidableEq I] in
theorem maskSign_mul (J : Finset I) (g h : MaskGroup I) :
    maskSign J (g * h) = maskSign J g * maskSign J h := by
  unfold maskSign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [toAdd_mul, Pi.add_apply]
  have hbit (a b : ZMod 2) :
      (if a + b = 1 then (-1 : ℂ) else 1) =
        (if a = 1 then -1 else 1) * (if b = 1 then -1 else 1) := by
    have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
      norm_num [show (1 : ZMod 2) + 1 = 0 by decide, show (2 : ZMod 2) = 0 by decide]
    all_goals decide
  exact hbit _ _

omit [Fintype I] [DecidableEq I] in
@[simp] theorem maskSign_conj (J : Finset I) (g : MaskGroup I) :
    star (maskSign J g) = maskSign J g := by
  simp [maskSign, apply_ite]

theorem maskSign_eq_pow (J : Finset I) (g : MaskGroup I) :
    maskSign J g = (-1 : ℂ) ^ (maskSet g ∩ J).card := by
  unfold maskSign
  rw [prod_ite]
  simp only [prod_const_one, mul_one, prod_const]
  congr 1
  congr 1
  ext i
  simp [maskSet, and_comm]

/-- Signed partial swaps form a self-adjoint representation of the mask group. -/
def signedSwap (J : Finset I) (g : MaskGroup I) :
    Matrix (TwoCopies I d) (TwoCopies I d) ℂ :=
  maskSign J g • swapMatrix (maskSet g)

theorem signedSwap_mul (J : Finset I) (g h : MaskGroup I) :
    signedSwap (d := d) J g * signedSwap J h = signedSwap J (g * h) := by
  simp [signedSwap, smul_smul,
    swapMatrix_mul, maskSet_mul, maskSign_mul, mul_comm]

theorem signedSwap_hermitian (J : Finset I) (g : MaskGroup I) :
    (signedSwap (d := d) J g)ᴴ = signedSwap J g := by
  simp [signedSwap, Matrix.conjTranspose_smul, swapMatrix_hermitian]

theorem card_maskGroup : Fintype.card (MaskGroup I) = 2 ^ Fintype.card I := by
  rw [Fintype.card_congr (Multiplicative.toAdd : MaskGroup I ≃ (I → ZMod 2))]
  simp

/-- The physical joint sign projector, including its normalization. -/
def shadowProjection (J : Finset I) : Matrix (TwoCopies I d) (TwoCopies I d) ℂ :=
  ParentSwapPositivity.representationAverage (signedSwap J)

theorem shadowProjection_isStarProjection (J : Finset I) :
    IsStarProjection (shadowProjection (d := d) J) :=
  ParentSwapPositivity.representationAverage_isStarProjection
    (signedSwap J) (signedSwap_mul J) (signedSwap_hermitian J)

/-- The normalized quadratic form is the signed subsystem-swap sum. -/
theorem shadowProjection_quadratic (J : Finset I) (v w : (I → Fin d) → ℂ) :
    star (fun p : TwoCopies I d => v p.1 * w p.2) ⬝ᵥ
        (shadowProjection J *ᵥ (fun p => v p.1 * w p.2)) =
      (2 ^ Fintype.card I : ℂ)⁻¹ *
        ∑ S : Finset I, (-1 : ℂ) ^ (S ∩ J).card * AS.swapExpectation S v w := by
  rw [shadowProjection, ParentSwapPositivity.representationAverage,
    Matrix.smul_mulVec, dotProduct_smul, Matrix.sum_mulVec, dotProduct_sum]
  simp only [signedSwap, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    swapMatrix_quadratic, maskSign_eq_pow, card_maskGroup, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  exact Equiv.sum_comp maskEquiv
    (fun S : Finset I => (-1 : ℂ) ^ (S ∩ J).card * AS.swapExpectation S v w)

/-- The fully antisymmetric projector uses one minus sign at every local swap. -/
theorem antisymmetricProjection_quadratic (v w : (I → Fin d) → ℂ) :
    star (fun p : TwoCopies I d => v p.1 * w p.2) ⬝ᵥ
        (shadowProjection univ *ᵥ (fun p => v p.1 * w p.2)) =
      (2 ^ Fintype.card I : ℂ)⁻¹ *
        ∑ S : Finset I, (-1 : ℂ) ^ S.card * AS.swapExpectation S v w := by
  simpa only [inter_univ] using shadowProjection_quadratic univ v w

/-- Positivity of every physical shadow sum, for two arbitrary pure input vectors. -/
theorem shadow_sum_nonneg (J : Finset I) (v w : (I → Fin d) → ℂ) :
    0 ≤ (∑ S : Finset I, (-1 : ℂ) ^ (S ∩ J).card * AS.swapExpectation S v w).re := by
  have h := ParentSwapPositivity.representation_sum_quadratic_nonneg
    (signedSwap (d := d) J) (signedSwap_mul J) (signedSwap_hermitian J)
    (fun p : TwoCopies I d => v p.1 * w p.2)
  have he (g : MaskGroup I) :
      star (fun p : TwoCopies I d => v p.1 * w p.2) ⬝ᵥ
          (signedSwap J g *ᵥ (fun p => v p.1 * w p.2)) =
        (-1 : ℂ) ^ (maskSet g ∩ J).card * AS.swapExpectation (maskSet g) v w := by
    rw [signedSwap, Matrix.smul_mulVec, dotProduct_smul, swapMatrix_quadratic,
      smul_eq_mul, maskSign_eq_pow]
  simp_rw [he] at h
  have hsum :
      (∑ g : MaskGroup I, (-1 : ℂ) ^ (maskSet g ∩ J).card * AS.swapExpectation (maskSet g) v w) =
        ∑ S : Finset I, (-1 : ℂ) ^ (S ∩ J).card * AS.swapExpectation S v w :=
    Equiv.sum_comp maskEquiv
      (fun S : Finset I => (-1 : ℂ) ^ (S ∩ J).card * AS.swapExpectation S v w)
  rw [hsum] at h
  exact h

end

end AME113Results.ParentSwapPhysical
