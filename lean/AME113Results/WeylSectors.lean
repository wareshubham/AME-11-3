import AME113Results.WeylSpectrum
import AME113Results.WeylParseval
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.FieldTheory.Finiteness

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

/-- The common eigenspace with the specified eigenvalue on each label. -/
def weylSector {n : ℕ} (ζ : ℂ) (L : Submodule Trit (PauliLabel n))
    (eigenvalue : L → ℂ) : Submodule ℂ (StateVector n 3) where
  carrier := {φ | ∀ w : L, matrixAct (weylMatrix ζ w.val) φ = eigenvalue w • φ}
  zero_mem' w := by simp [matrixAct_zero_vector]
  add_mem' hφ hψ w := by rw [matrixAct_add, hφ w, hψ w, smul_add]
  smul_mem' a _ hφ w := by rw [matrixAct_smul, hφ w, smul_comm]

theorem mem_weylSector {n : ℕ} {ζ : ℂ} {L : Submodule Trit (PauliLabel n)}
    {c : L → ℂ} {φ : StateVector n 3} :
    φ ∈ weylSector ζ L c ↔ ∀ w : L, matrixAct (weylMatrix ζ w.val) φ = c w • φ := Iff.rfl

theorem weylSector_eigenvector {n : ℕ} {ζ : ℂ} {L : Submodule Trit (PauliLabel n)}
    {c : L → ℂ} {φ : StateVector n 3} (hφ : φ ∈ weylSector ζ L c) (w : L) :
    weylMatrix ζ w.val *ᵥ (φ : Config n 3 → ℂ) = c w • (φ : Config n 3 → ℂ) := by
  exact congrArg (fun v : StateVector n 3 => (v : Config n 3 → ℂ)) (mem_weylSector.mp hφ w)

theorem matrixAct_weylSector {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    {L : Submodule Trit (PauliLabel n)} {c : L → ℂ} {φ : StateVector n 3}
    (hφ : φ ∈ weylSector ζ L c) {u : PauliLabel n} (hu : u ∈ pauliCentralizer L) :
    matrixAct (weylMatrix ζ u) φ ∈ weylSector ζ L c := by
  apply mem_weylSector.mpr
  intro w
  have hc := weyl_commutation hζ u w.val
  rw [mem_pauliCentralizer.mp hu _ w.property, neg_zero, ternaryCharacter_zero, one_smul] at hc
  rw [matrixAct_mul, ← hc, ← matrixAct_mul, mem_weylSector.mp hφ w, matrixAct_smul]

theorem adjoint_matrixAct_weylSector {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    {L : Submodule Trit (PauliLabel n)} {c : L → ℂ} {φ : StateVector n 3}
    (hφ : φ ∈ weylSector ζ L c) {u : PauliLabel n} (hu : u ∈ pauliCentralizer L) :
    matrixAct (weylMatrix ζ u)ᴴ φ ∈ weylSector ζ L c := by
  let U := weylMatrix ζ u
  have hc : Uᴴ = U*U := by
    calc
      Uᴴ = Uᴴ * (U*U^2) := by rw [← pow_succ', weyl_pow_three hζ u, mul_one]
      _ = U*U := by rw [← Matrix.mul_assoc, weyl_conjTranspose_mul_self hζ u, one_mul, pow_two]
  rw [show weylMatrix ζ u = U from rfl, hc, ← matrixAct_mul]
  exact matrixAct_weylSector hζ (matrixAct_weylSector hζ hφ hu) hu

theorem expectation_starProjection_add {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    {L : Submodule Trit (PauliLabel n)} (c : L → ℂ) (ψ : StateVector n 3)
    {u : PauliLabel n} (hu : u ∈ pauliCentralizer L) :
    let P := (weylSector ζ L c).starProjection ψ
    expectation ψ (weylMatrix ζ u) =
      expectation P (weylMatrix ζ u) + expectation (ψ-P) (weylMatrix ζ u) := by
  dsimp only
  let S := weylSector ζ L c
  let P := S.starProjection ψ
  let Q := ψ-P
  let U := weylMatrix ζ u
  change expectation ψ U = expectation P U + expectation Q U
  have hp : P ∈ S := S.starProjection_apply_mem ψ
  have hqp : ⟪Q, matrixAct U P⟫_ℂ = 0 :=
    S.starProjection_inner_eq_zero ψ _ (matrixAct_weylSector hζ hp hu)
  have hpq : ⟪P, matrixAct U Q⟫_ℂ = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose U, ← matrixAct_inner_adjoint, inner_eq_zero_symm]
    exact S.starProjection_inner_eq_zero ψ _ (adjoint_matrixAct_weylSector hζ hp hu)
  have hsplit : ψ = P+Q := (add_sub_cancel P ψ).symm
  simp only [expectation_inner]
  calc
    _ = ⟪P+Q, matrixAct U (P+Q)⟫_ℂ := congrArg (fun v => ⟪v, matrixAct U v⟫_ℂ) hsplit
    _ = _ := by
      rw [matrixAct_add, inner_add_left, inner_add_right, inner_add_right, hqp, hpq, add_zero, zero_add]

theorem weylSector_projection_norm_split {n : ℕ} {ζ : ℂ}
    {L : Submodule Trit (PauliLabel n)} (c : L → ℂ) (ψ : StateVector n 3) :
    let P := (weylSector ζ L c).starProjection ψ
    ‖P‖^2 + ‖ψ-P‖^2 = ‖ψ‖^2 := by
  dsimp only
  let S := weylSector ζ L c
  let P := S.starProjection ψ
  have h := S.starProjection_inner_eq_zero ψ P (S.starProjection_apply_mem ψ)
  simpa only [pow_two, add_sub_cancel] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero P (ψ-P) (inner_eq_zero_symm.mp h)).symm

/-- Rescaling a vector by a real coefficient rescales the quadratic expectation. -/
theorem expectation_real_smul {n : ℕ} (t : ℝ) (φ : StateVector n 3)
    (A : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation ((t : ℂ) • φ) A = (t : ℂ)^2 * expectation φ A := by
  simp only [expectation_inner, matrixAct_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  ring

theorem weylSector_projection_overlap {n : ℕ} {ζ : ℂ}
    {L : Submodule Trit (PauliLabel n)} (c : L → ℂ) (ψ : StateVector n 3)
    (φ : StateVector n 3) (hφ : ‖φ‖ = 1) (hm : φ ∈ weylSector ζ L c)
    (hS : ((‖(weylSector ζ L c).starProjection ψ‖ : ℝ) : ℂ) • φ =
      (weylSector ζ L c).starProjection ψ) :
    ‖⟪φ,ψ⟫_ℂ‖^2 = ‖(weylSector ζ L c).starProjection ψ‖^2 := by
  let S := weylSector ζ L c
  let P := S.starProjection ψ
  have hz : ⟪ψ-P, φ⟫_ℂ = 0 := S.starProjection_inner_eq_zero ψ φ hm
  have h : ⟪φ,ψ⟫_ℂ = ⟪φ,P⟫_ℂ := by
    have hh := inner_eq_zero_symm.mp hz
    rwa [inner_sub_right, sub_eq_zero] at hh
  have hinner : ⟪φ,P⟫_ℂ = (‖P‖ : ℂ) := by
    calc
      _ = ⟪φ, (‖P‖ : ℂ) • φ⟫_ℂ := congrArg (fun v => ⟪φ,v⟫_ℂ) hS.symm
      _ = _ := by rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]; norm_num
  rw [h, hinner, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

/-- A nonzero sector projection is a positive real multiple of a unit vector
in the same sector. -/
theorem weylSector_normalized_projection {n : ℕ} {ζ : ℂ}
    {L : Submodule Trit (PauliLabel n)} (c : L → ℂ) (ψ : StateVector n 3)
    (h : (weylSector ζ L c).starProjection ψ ≠ 0) :
    let P := (weylSector ζ L c).starProjection ψ
    ∃ φ ∈ weylSector ζ L c, ‖φ‖ = 1 ∧ (‖P‖ : ℂ) • φ = P := by
  dsimp only
  let S := weylSector ζ L c
  let P := S.starProjection ψ
  let r : ℝ := ‖P‖
  have hr : 0 < r := norm_pos_iff.mpr h
  refine ⟨((r⁻¹ : ℝ) : ℂ) • P, S.smul_mem _ (S.starProjection_apply_mem ψ), ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]

/-- A low-weight operator that commutes with the sector has expectation
bounded by the leakage-to-mass ratio in the normalized projection. -/
theorem ame_weylSector_expectation_le_leakage
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (c : L → ℂ) (φ : StateVector 11 3)
    (hP : 0 < ‖(weylSector ζ L c).starProjection ψ‖^2)
    (hscale : (‖(weylSector ζ L c).starProjection ψ‖ : ℂ) • φ =
      (weylSector ζ L c).starProjection ψ)
    {u : PauliLabel 11} (hu : u ∈ pauliCentralizer L) (hu0 : u ≠ 0) (hw : pauliWeight u ≤ 5) :
    ‖expectation φ (weylMatrix ζ u)‖ ≤
      ‖ψ - (weylSector ζ L c).starProjection ψ‖^2 / ‖(weylSector ζ L c).starProjection ψ‖^2 := by
  let P := (weylSector ζ L c).starProjection ψ
  have he := expectation_starProjection_add hζ.pow_eq_one c ψ hu
  change expectation ψ (weylMatrix ζ u) = expectation P (weylMatrix ζ u) +
    expectation (ψ-P) (weylMatrix ζ u) at he
  rw [ame_weyl_expectation_zero hψ hζ hu0 hw, eq_comm, add_eq_zero_iff_eq_neg] at he
  have hn : ‖expectation P (weylMatrix ζ u)‖ ≤ ‖ψ-P‖^2 := by
    rw [he, norm_neg]
    exact weyl_expectation_norm_le hζ.pow_eq_one u _
  have hrescale := expectation_real_smul ‖P‖ φ (weylMatrix ζ u)
  rw [hscale] at hrescale
  rw [hrescale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hn
  exact (le_div_iff₀ hP).mpr (by rwa [mul_comm])

end AME113Results
