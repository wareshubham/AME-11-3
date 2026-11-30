import AME113Results.ConditionalAntisymmetricPhysical
import AME113Results.ASHaarSwap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Haar mean of the physical conditional purity defect

For every unitary-invariant probability on the complex logical unit sphere,
the actual conditional five-cut defect has mean `1/2`. The fourth moment is
proved from invariance in `ASHaarMoments`, not assumed as an input.
-/

namespace AME113Results.AS

set_option backward.isDefEq.respectTransparency false

open OpenQuantumProblem35 Finset MeasureTheory
open scoped BigOperators Matrix

noncomputable section

def haarCoefficients (y : LogicalSpace) : Fin 3 → ℂ :=
  fun a => (Real.sqrt 3 : ℂ) * y a

def normalizedBranch (ψ : StateVector 11 3) (a : Fin 3) : Config 10 3 → ℂ :=
  fun z => (Real.sqrt 3 : ℂ) * ψ (Fin.cons a z)

theorem haar_superposition (ψ : StateVector 11 3) (y : LogicalSpace) :
    branchSuperposition (normalizedBranch ψ) y = conditionalAmplitude ψ (haarCoefficients y) := by
  funext z
  unfold branchSuperposition logicalLinearForm normalizedBranch conditionalAmplitude haarCoefficients
  exact sum_congr rfl fun _ _ => by ring

theorem haar_coefficients_norm (y : LogicalSpace) (hy : ‖y‖=1) :
    ∑ a, ‖haarCoefficients y a‖^2 = 3 := by
  have hn : ∑ a : Fin 3, ‖y a‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hy]
    norm_num
  have hs : ‖(Real.sqrt 3 : ℂ)‖^2 = (3 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  simp only [haarCoefficients, norm_mul, mul_pow]
  rw [← mul_sum, hs, hn, mul_one]

/-- These are genuinely normalized physical conditional vectors almost surely. -/
theorem haar_conditional_normalized {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {μ : Measure LogicalSpace} (hμ : IsSphereHaar μ) :
    ∀ᵐ y ∂μ, ∑ z : Config 10 3,
      ‖conditionalAmplitude ψ (haarCoefficients y) z‖^2 = 1 := by
  filter_upwards [hμ.1] with y hy
  exact conditional_normalized hψ _ (haar_coefficients_norm y hy)

theorem reduced_scalar {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (S : Finset I) (c : ℂ) (v : (I → Fin d) → ℂ) :
    reduced S (fun z => c*v z) = (c*star c) • reduced S v := by
  ext u w
  simp only [reduced, star_mul, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem normalizedBranch_reduced (ψ : StateVector 11 3) (S : Finset (Fin 10))
    (a : Fin 3) : reduced S (normalizedBranch ψ a) = (3 : ℂ) • branchReduced S ψ a a := by
  unfold normalizedBranch
  rw [reduced_scalar]
  have hs : (Real.sqrt 3 : ℂ) * star (Real.sqrt 3 : ℂ) = 3 := by
    rw [Complex.star_def, Complex.conj_ofReal, ← pow_two]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hs]
  rfl

theorem normalizedBranch_five_reduced {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 10)) (hS : S.card=5) :
    (∑ a : Fin 3, reduced S (normalizedBranch ψ a)) = (1/81 : ℂ) • 1 := by
  simp_rw [normalizedBranch_reduced]
  rw [← smul_sum, ame_sum_branchReduced hψ S (by omega), smul_smul, hS]
  norm_num

theorem sum_branch_swap_five {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 10)) (hS : S.card=5) :
    (∑ a : Fin 3, ∑ b : Fin 3,
      swapExpectation S (normalizedBranch ψ a) (normalizedBranch ψ b)) = (1/27 : ℂ) := by
  simp_rw [swapExpectation_eq_trace]
  have he : (∑ a : Fin 3, ∑ b : Fin 3,
      Matrix.trace (reduced S (normalizedBranch ψ a) * reduced S (normalizedBranch ψ b))) =
      Matrix.trace ((∑ a : Fin 3, reduced S (normalizedBranch ψ a)) *
        (∑ b : Fin 3, reduced S (normalizedBranch ψ b))) := by
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
    rw [sum_comm]
  rw [he, normalizedBranch_five_reduced hψ S hS, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one]
  norm_num [card_configOn, hS]

theorem conditional_purity_haar_integrable {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (ψ : StateVector 11 3) (S : Finset (Fin 10)) :
    Integrable (fun y => purity S (conditionalAmplitude ψ (haarCoefficients y))) μ := by
  have h := (swapExpectation_superposition_integrable hμ S (normalizedBranch ψ)).re
  simpa only [swapExpectation_self, RCLike.re_eq_complex_re, Complex.ofReal_re,
    haar_superposition] using h

/-- Each physical five-site cut separately has mean purity `1/162`. -/
theorem conditional_five_purity_haar_mean {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {μ : Measure LogicalSpace} [IsProbabilityMeasure μ] (hμ : IsSphereHaar μ)
    (S : Finset (Fin 10)) (hS : S.card=5) :
    (∫ y, purity S (conditionalAmplitude ψ (haarCoefficients y)) ∂μ) = (1/162 : ℝ) := by
  have hc : Sᶜ.card=5 := by simp [Finset.card_compl, hS]
  have h := integral_swapExpectation_superposition hμ S (normalizedBranch ψ)
  rw [sum_branch_swap_five hψ S hS, sum_branch_swap_five hψ Sᶜ hc] at h
  simp_rw [swapExpectation_self, haar_superposition] at h
  rw [integral_complex_ofReal] at h
  have hr := congrArg Complex.re h
  norm_num at hr
  exact hr

/-- AS-05 Haar mean, for an actual invariant sphere probability and actual AME
conditional reduced-density matrices. -/
theorem conditional_purity_haar_mean_of_ame {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {μ : Measure LogicalSpace} [IsProbabilityMeasure μ] (hμ : IsSphereHaar μ) :
    (∫ y, conditionalAverageDefect ψ (haarCoefficients y) ∂μ) = (1/2 : ℝ) := by
  unfold conditionalAverageDefect
  rw [integral_div, integral_finsetSum]
  · have he (S : Finset (Fin 10)) (hS : S ∈ fiveCuts) :
        (∫ y, (243 * purity S (conditionalAmplitude ψ (haarCoefficients y)) - 1) ∂μ) =
          (1/2 : ℝ) := by
      rw [integral_sub ((conditional_purity_haar_integrable hμ ψ S).const_mul 243)
        (integrable_const 1), integral_const_mul,
        conditional_five_purity_haar_mean hψ hμ S (mem_fiveCuts S |>.mp hS)]
      norm_num
    rw [sum_congr rfl he]
    norm_num [card_fiveCuts]
  · intro S _
    exact ((conditional_purity_haar_integrable hμ ψ S).const_mul 243).sub (integrable_const 1)

/-- The same Haar mean holds for every conditioned physical site and every
choice of local bases. -/
theorem conditional_purity_haar_mean_at_every_site_and_basis
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (j : Fin 11)
    (U : Fin 11 → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i))
    {μ : Measure LogicalSpace} [IsProbabilityMeasure μ] (hμ : IsSphereHaar μ) :
    (∫ y, conditionalAverageDefect (stateAtSiteBasis ψ j U) (haarCoefficients y) ∂μ) =
      (1/2 : ℝ) :=
  conditional_purity_haar_mean_of_ame (isAME_stateAtSiteBasis hψ j U hU) hμ

end
end AME113Results.AS
