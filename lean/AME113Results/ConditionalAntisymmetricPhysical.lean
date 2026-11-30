import AME113Results.ASPureCoefficient
import AME113Results.ASProjectionBound
import AME113Results.ParentSwapPhysical
import AME113Results.Relabel

/-!
# Physical conditional antisymmetric purity interval

The theorem in this file starts with the actual `IsAME` hypothesis and the
normalization of an actual conditional vector. All partial traces, local
swaps, the antisymmetric projection, its mixed row trace, and the five-cut
purity identity are constructed and proved in the imported modules.
-/

namespace AME113Results.AS

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

abbrev ConditionalTwoCopies := ParentSwapPhysical.TwoCopies (Fin 10) 3

def antisymmetricProjection : Matrix ConditionalTwoCopies ConditionalTwoCopies ℂ :=
  ParentSwapPhysical.shadowProjection univ

theorem antisymmetricProjection_isStarProjection :
    IsStarProjection antisymmetricProjection :=
  ParentSwapPhysical.shadowProjection_isStarProjection univ

theorem antisymmetric_quadratic (v w : Config 10 3 → ℂ) :
    quadratic antisymmetricProjection (fun p => v p.1 * w p.2) =
      (∑ S : Finset (Fin 10), (-1 : ℝ)^S.card * (swapExpectation S v w).re) / 1024 := by
  unfold quadratic antisymmetricProjection
  rw [ParentSwapPhysical.antisymmetricProjection_quadratic]
  have hs (S : Finset (Fin 10)) :
      (-1 : ℂ)^S.card = (((-1 : ℝ)^S.card : ℝ) : ℂ) := by push_cast; rfl
  simp_rw [hs]
  norm_num only [Fintype.card_fin, pow_succ, pow_zero] at *
  simp only [Complex.mul_re, Complex.re_sum, Complex.im_sum,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  norm_num
  ring

theorem antisymmetric_quadratic_self (v : Config 10 3 → ℂ) :
    quadratic antisymmetricProjection (fun p => v p.1 * v p.2) = antisymmetricValue v := by
  rw [antisymmetric_quadratic]
  simp only [swapExpectation_self, Complex.ofReal_re, antisymmetricValue]

theorem antisymmetricValue_nonneg (v : Config 10 3 → ℂ) : 0 ≤ antisymmetricValue v := by
  rw [← antisymmetric_quadratic_self, projection_quadratic_eq _
    antisymmetricProjection_isStarProjection]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem physical_mixed_row_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3) :
    3 * ∑ a : Fin 3, quadratic antisymmetricProjection
      (fun p => conditionalAmplitude ψ x p.1 * ψ (Fin.cons a p.2)) = 1/6912 := by
  have h := congrArg Complex.re (mixed_antisymmetric_coefficient hψ x hx)
  have hs (S : Finset (Fin 10)) :
      (-1 : ℂ)^S.card = (((-1 : ℝ)^S.card : ℝ) : ℂ) := by push_cast; rfl
  have hsr (S : Finset (Fin 10)) : ((-1 : ℂ)^S.card).re = (-1 : ℝ)^S.card := by
    rw [hs]
    rfl
  have hsi (S : Finset (Fin 10)) : ((-1 : ℂ)^S.card).im = 0 := by
    rw [hs]
    rfl
  unfold mixedBranchOverlap at h
  simp_rw [hs] at h
  norm_num [Complex.div_re, Complex.mul_re, Complex.re_sum, Complex.im_sum] at h
  simp only [hsr, hsi, zero_mul, sum_const_zero, sub_zero] at h
  have hq (a : Fin 3) :
      quadratic antisymmetricProjection
        (fun p => conditionalAmplitude ψ x p.1 * ψ (Fin.cons a p.2)) =
      (∑ S : Finset (Fin 10), (-1 : ℝ)^S.card *
        (swapExpectation S (conditionalAmplitude ψ x) (fun z => ψ (Fin.cons a z))).re) / 1024 :=
    antisymmetric_quadratic (conditionalAmplitude ψ x) (fun z => ψ (Fin.cons a z))
  simp_rw [hq]
  have he :
      3 * (∑ a : Fin 3, (∑ S : Finset (Fin 10), (-1 : ℝ)^S.card *
        (swapExpectation S (conditionalAmplitude ψ x) (fun z => ψ (Fin.cons a z))).re) / 1024) =
      (∑ S : Finset (Fin 10), (-1 : ℝ)^S.card *
        (3 * ∑ a : Fin 3,
          (swapExpectation S (conditionalAmplitude ψ x) (fun z => ψ (Fin.cons a z))).re)) / 1024 := by
    simp only [div_eq_mul_inv, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    apply sum_congr rfl
    intro a _
    ring
  rw [he]
  linarith

/-- The upper projection bound is derived from the actual conditional branch
vectors and the physical mixed swap row trace. -/
theorem conditional_antisymmetricValue_le {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3) :
    antisymmetricValue (conditionalAmplitude ψ x) ≤ 1/6912 := by
  let v := conditionalAmplitude ψ x
  let F : Fin 3 → ConditionalTwoCopies → ℂ :=
    fun a p => v p.1 * ψ (Fin.cons a p.2)
  have he : (fun p : ConditionalTwoCopies => ∑ a, x a * F a p) =
      (fun p => v p.1 * v p.2) := by
    funext p
    dsimp [F]
    change (∑ a, x a * (v p.1 * ψ (Fin.cons a p.2))) =
      v p.1 * ∑ a, x a * ψ (Fin.cons a p.2)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have h := projection_combination_le antisymmetricProjection
    antisymmetricProjection_isStarProjection x F
  rw [he, hx, antisymmetric_quadratic_self] at h
  change antisymmetricValue (conditionalAmplitude ψ x) ≤
    3 * ∑ a, quadratic antisymmetricProjection
      (fun p => conditionalAmplitude ψ x p.1 * ψ (Fin.cons a p.2)) at h
  rw [physical_mixed_row_trace hψ x hx] at h
  exact h

/-- AS-05, with all physical hypotheses discharged: every normalized contraction
of one qutrit of an AME(11,3) has average five-cut defect in `[3/7,4/7]`. -/
theorem conditional_purity_interval_of_ame {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ)
    (hx : ∑ z : Config 10 3, ‖conditionalAmplitude ψ x z‖^2 = 1) :
    3/7 ≤ conditionalAverageDefect ψ x ∧ conditionalAverageDefect ψ x ≤ 4/7 := by
  have hcoeff := conditional_coefficients_of_normalized hψ x hx
  have hlo := antisymmetricValue_nonneg (conditionalAmplitude ψ x)
  have hhi := conditional_antisymmetricValue_le hψ x hcoeff
  rw [conditionalAverageDefect_eq hψ x hcoeff]
  constructor <;> linarith

/-- The same physical result with the conventional Hilbert-space norm. -/
theorem conditional_purity_interval_of_ame_norm {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ)
    (hx : ‖mkStateVector (conditionalAmplitude ψ x)‖ = 1) :
    3/7 ≤ conditionalAverageDefect ψ x ∧ conditionalAverageDefect ψ x ≤ 4/7 := by
  apply conditional_purity_interval_of_ame hψ x
  have hn := EuclideanSpace.norm_sq_eq (mkStateVector (conditionalAmplitude ψ x))
  rw [hx] at hn
  simpa using hn.symm

/-- Move the selected physical qutrit to the first tensor coordinate, after an
arbitrary local unitary choice of bases at all eleven sites. -/
def stateAtSiteBasis (ψ : StateVector 11 3) (j : Fin 11)
    (U : Fin 11 → QutritMatrix) : StateVector 11 3 :=
  permuteState (Equiv.swap j 0) (productBasisTransform U ψ)

theorem isAME_stateAtSiteBasis {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (j : Fin 11) (U : Fin 11 → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i)) :
    IsAME (stateAtSiteBasis ψ j U) := by
  have h := isAME_productRelabel (isAME_productBasisTransform hψ U hU)
    (Equiv.swap j 0) (fun _ => Equiv.refl (Fin 3))
  exact h

/-- The interval holds at every physical site and in every product basis. -/
theorem conditional_purity_interval_at_every_site_and_basis
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (j : Fin 11)
    (U : Fin 11 → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i))
    (x : Fin 3 → ℂ)
    (hx : ‖mkStateVector (conditionalAmplitude (stateAtSiteBasis ψ j U) x)‖ = 1) :
    3/7 ≤ conditionalAverageDefect (stateAtSiteBasis ψ j U) x ∧
      conditionalAverageDefect (stateAtSiteBasis ψ j U) x ≤ 4/7 :=
  conditional_purity_interval_of_ame_norm (isAME_stateAtSiteBasis hψ j U hU) x hx

end
end AME113Results.AS
