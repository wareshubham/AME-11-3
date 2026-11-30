import AME113Results.WeylSectors

/-! Actual large joint Weyl sectors force large physical Weyl expectations. -/

namespace AME113Results.WeylSectorLowerBound

open OpenQuantumProblem35
open scoped Matrix InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem expectation_eigen_norm {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (P : StateVector n 3) (hP : P ≠ 0) (c : ℂ)
    (he : matrixAct (weylMatrix ζ u) P = c • P) :
    ‖expectation P (weylMatrix ζ u)‖ = ‖P‖^2 := by
  have hp : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hn := congrArg norm he
  rw [matrixAct_norm_of_unitary _ (weyl_conjTranspose_mul_self hζ u),norm_smul] at hn
  have hc : ‖c‖ = 1 := by nlinarith
  rw [expectation_inner,he,inner_smul_right,inner_self_eq_norm_sq_to_K,norm_mul,hc,one_mul]
  rw [norm_pow]
  change ‖(‖P‖ : ℂ)‖^2 = ‖P‖^2
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg P)]

/-- A sector of actual squared mass `M` gives the lower bound `2M−1`
for every label in its isotropic label space. -/
theorem expectation_norm_lower {ζ : ℂ} (hζ : ζ^3 = 1)
    {L : Submodule Trit (PauliLabel n)} (hL : IsIsotropic L)
    (c : L → ℂ) (ψ : StateVector n 3) (hψ : ‖ψ‖ = 1)
    (hP : 0 < ‖(weylSector ζ L c).starProjection ψ‖^2) (u : L) :
    2*‖(weylSector ζ L c).starProjection ψ‖^2-1 ≤ ‖expectation ψ (weylMatrix ζ u.val)‖ := by
  let P := (weylSector ζ L c).starProjection ψ
  have hp0 : P ≠ 0 := by
    intro hz
    have hh := hP
    change 0 < ‖P‖^2 at hh
    simp [hz] at hh
  have hp := (weylSector ζ L c).starProjection_apply_mem ψ
  have he := expectation_starProjection_add hζ c ψ (le_pauliCentralizer hL u.property)
  have hsplit := weylSector_projection_norm_split (ζ := ζ) c ψ
  rw [hψ] at hsplit
  have hnP := expectation_eigen_norm hζ u.val P hp0 (c u) (mem_weylSector.mp hp u)
  have hnQ := weyl_expectation_norm_le hζ u.val (ψ-P)
  change expectation ψ (weylMatrix ζ u.val) =
    expectation P (weylMatrix ζ u.val)+expectation (ψ-P) (weylMatrix ζ u.val) at he
  have hsub : expectation ψ (weylMatrix ζ u.val)-expectation (ψ-P) (weylMatrix ζ u.val) =
      expectation P (weylMatrix ζ u.val) := by rw [he]; abel
  have ht := norm_sub_le (expectation ψ (weylMatrix ζ u.val))
    (expectation (ψ-P) (weylMatrix ζ u.val))
  rw [hsub,hnP] at ht
  change 2*‖P‖^2-1 ≤ _
  change ‖P‖^2+‖ψ-P‖^2 = 1^2 at hsplit
  nlinarith

/-- The convenient fixed lower bound used in the shortening argument. -/
theorem expectation_norm_ge_three_quarters {ζ : ℂ} (hζ : ζ^3 = 1)
    {L : Submodule Trit (PauliLabel n)} (hL : IsIsotropic L)
    (c : L → ℂ) (ψ : StateVector n 3) (hψ : ‖ψ‖ = 1)
    (hP : (7/8 : ℝ) ≤ ‖(weylSector ζ L c).starProjection ψ‖^2) (u : L) :
    (3/4 : ℝ) ≤ ‖expectation ψ (weylMatrix ζ u.val)‖ := by
  have hp0 : 0 < ‖(weylSector ζ L c).starProjection ψ‖^2 := lt_of_lt_of_le (by norm_num) hP
  have h := expectation_norm_lower hζ hL c ψ hψ hp0 u
  linarith

end
end AME113Results.WeylSectorLowerBound
