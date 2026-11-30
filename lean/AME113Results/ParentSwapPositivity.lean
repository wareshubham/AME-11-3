import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Positivity of joint signed swap projections

The statements are independent of any AME hypothesis.  Commuting self-adjoint
involutions have positive joint sign projectors.  Local two-copy swap matrices
provide the instance used by the physical shadow inequalities.
-/

namespace AME113Results.ParentSwapPositivity

open scoped BigOperators Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `+1` spectral projector of an involution. -/
noncomputable def plusProjection (U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (1 + U)

theorem plusProjection_isStarProjection (U : Matrix ι ι ℂ)
    (hU : Uᴴ = U) (hUU : U * U = 1) : IsStarProjection (plusProjection U) := by
  refine ⟨?_, ?_⟩
  · change plusProjection U * plusProjection U = plusProjection U
    unfold plusProjection
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hh : (1 + U) * (1 + U) = (2 : ℂ) • (1 + U) := by
      simp only [add_mul, mul_add, one_mul, mul_one, hUU]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hh, smul_smul]
    norm_num
  · change (plusProjection U)ᴴ = plusProjection U
    simp [plusProjection, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hU]

theorem plusProjection_commute {U V : Matrix ι ι ℂ} (h : Commute U V) :
    Commute (plusProjection U) (plusProjection V) := by
  change plusProjection U * plusProjection V = plusProjection V * plusProjection U
  simp only [plusProjection, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [add_mul, mul_add, one_mul, mul_one]
  rw [h.eq]
  abel

/-- Negating the involution selects its `-1` eigenspace. -/
noncomputable def signedInvolution (U : Matrix ι ι ℂ) (negative : Bool) : Matrix ι ι ℂ :=
  if negative then -U else U

omit [Fintype ι] [DecidableEq ι] in
theorem signedInvolution_hermitian (U : Matrix ι ι ℂ) (negative : Bool)
    (hU : Uᴴ = U) : (signedInvolution U negative)ᴴ = signedInvolution U negative := by
  cases negative <;> simp [signedInvolution, hU]

theorem signedInvolution_square (U : Matrix ι ι ℂ) (negative : Bool)
    (hUU : U * U = 1) : signedInvolution U negative * signedInvolution U negative = 1 := by
  cases negative <;> simp [signedInvolution, hUU]

omit [DecidableEq ι] in
theorem signedInvolution_commute {U V : Matrix ι ι ℂ} (negativeU negativeV : Bool)
    (h : Commute U V) :
    Commute (signedInvolution U negativeU) (signedInvolution V negativeV) := by
  cases negativeU <;> cases negativeV <;>
    simpa [signedInvolution, commute_iff_eq] using h.eq

/-- A product of pairwise commuting orthogonal projections is a projection. -/
theorem list_prod_isStarProjection (L : List (Matrix ι ι ℂ))
    (hP : ∀ P ∈ L, IsStarProjection P)
    (hC : L.Pairwise Commute) : IsStarProjection L.prod := by
  induction L with
  | nil => simp
  | cons P L ih =>
    rw [List.pairwise_cons] at hC
    rw [List.prod_cons]
    exact (hP P (List.mem_cons_self)).mul
      (ih (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)) hC.2)
      (Commute.list_prod_right L P hC.1)

/-- The joint projector for a prescribed pattern of symmetric/antisymmetric signs. -/
noncomputable def jointProjection {n : ℕ} (U : Fin n → Matrix ι ι ℂ)
    (negative : Fin n → Bool) : Matrix ι ι ℂ :=
  (List.ofFn fun i => plusProjection (signedInvolution (U i) (negative i))).prod

theorem jointProjection_isStarProjection {n : ℕ} (U : Fin n → Matrix ι ι ℂ)
    (negative : Fin n → Bool) (hU : ∀ i, (U i)ᴴ = U i)
    (hUU : ∀ i, U i * U i = 1) (hC : ∀ i j, Commute (U i) (U j)) :
    IsStarProjection (jointProjection U negative) := by
  apply list_prod_isStarProjection
  · intro P hP
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hP
    exact plusProjection_isStarProjection _
      (signedInvolution_hermitian _ _ (hU i))
      (signedInvolution_square _ _ (hUU i))
  · rw [List.pairwise_ofFn]
    intro i j _
    exact plusProjection_commute (signedInvolution_commute _ _ (hC i j))

omit [DecidableEq ι] in
theorem projection_posSemidef {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    P.PosSemidef := by
  have hs : Pᴴ = P := hP.isSelfAdjoint
  have hi : P * P = P := hP.isIdempotentElem
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hs, hi] at h

omit [DecidableEq ι] in
theorem projection_quadratic_eq_self {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (v : ι → ℂ) :
    star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ v) := by
  have hs : Pᴴ = P := hP.isSelfAdjoint
  have hi : P * P = P := hP.isIdempotentElem
  rw [Matrix.star_mulVec, hs, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hi]

omit [DecidableEq ι] in
theorem projection_quadratic_zero_iff {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (v : ι → ℂ) :
    star v ⬝ᵥ (P *ᵥ v) = 0 ↔ P *ᵥ v = 0 := by
  rw [← projection_quadratic_eq_self hP v, dotProduct_star_self_eq_zero]

theorem jointProjection_posSemidef {n : ℕ} (U : Fin n → Matrix ι ι ℂ)
    (negative : Fin n → Bool) (hU : ∀ i, (U i)ᴴ = U i)
    (hUU : ∀ i, U i * U i = 1) (hC : ∀ i j, Commute (U i) (U j)) :
    (jointProjection U negative).PosSemidef :=
  projection_posSemidef (jointProjection_isStarProjection U negative hU hUU hC)

/-- Every signed swap sector has a nonnegative probability on every vector. -/
theorem jointProjection_quadratic_nonneg {n : ℕ} (U : Fin n → Matrix ι ι ℂ)
    (negative : Fin n → Bool) (hU : ∀ i, (U i)ᴴ = U i)
    (hUU : ∀ i, U i * U i = 1) (hC : ∀ i j, Commute (U i) (U j)) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (jointProjection U negative *ᵥ v)).re := by
  have h := (jointProjection_posSemidef U negative hU hUU hC).dotProduct_mulVec_nonneg v
  exact (Complex.nonneg_iff.mp h).1

section FiniteGroupAverage

omit [DecidableEq ι]

variable {G : Type*} [Group G] [Fintype G]

/-- Average of a finite matrix representation. -/
noncomputable def representationAverage (R : G → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, R g

theorem representation_sum_square (R : G → Matrix ι ι ℂ)
    (hmul : ∀ g h, R g * R h = R (g * h)) :
    (∑ g, R g) * (∑ g, R g) = (Fintype.card G : ℂ) • ∑ g, R g := by
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, hmul]
  have hrow (g : G) : (∑ h, R (g * h)) = ∑ h, R h :=
    Equiv.sum_comp (Equiv.mulLeft g) R
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- The finite representation average is a true orthogonal projector. -/
theorem representationAverage_isStarProjection (R : G → Matrix ι ι ℂ)
    (hmul : ∀ g h, R g * R h = R (g * h)) (hstar : ∀ g, (R g)ᴴ = R g) :
    IsStarProjection (representationAverage R) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · change representationAverage R * representationAverage R = representationAverage R
    unfold representationAverage
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, representation_sum_square R hmul,
      smul_smul]
    congr 1
    field_simp
  · change (representationAverage R)ᴴ = representationAverage R
    simp [representationAverage, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hstar]

theorem representationAverage_posSemidef (R : G → Matrix ι ι ℂ)
    (hmul : ∀ g h, R g * R h = R (g * h)) (hstar : ∀ g, (R g)ᴴ = R g) :
    (representationAverage R).PosSemidef :=
  projection_posSemidef (representationAverage_isStarProjection R hmul hstar)

/-- The unnormalized sum of the signed swap expectations is nonnegative.
The representation may already include any real sign character of the group. -/
theorem representation_sum_quadratic_nonneg (R : G → Matrix ι ι ℂ)
    (hmul : ∀ g h, R g * R h = R (g * h)) (hstar : ∀ g, (R g)ᴴ = R g)
    (v : ι → ℂ) :
    0 ≤ (∑ g, star v ⬝ᵥ (R g *ᵥ v)).re := by
  have h := (representationAverage_posSemidef R hmul hstar).dotProduct_mulVec_nonneg v
  have hnonneg := (Complex.nonneg_iff.mp h).1
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have he :
      (star v ⬝ᵥ (representationAverage R *ᵥ v)).re =
        (Fintype.card G : ℝ)⁻¹ * (∑ g, star v ⬝ᵥ (R g *ᵥ v)).re := by
    simp [representationAverage, Matrix.smul_mulVec, Matrix.sum_mulVec,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, Complex.mul_re]
  rw [he] at hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg (inv_pos.mpr hc)

end FiniteGroupAverage

end AME113Results.ParentSwapPositivity
