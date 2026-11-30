import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Conditional antisymmetric contraction: the Gram-operator core

This module proves a general finite-family Gram contraction inequality, the
exact eleven-term swap coefficient, and the resulting conditional-purity
interval. The input `hgram` is the scalar partial-trace identity for the
Gram operator, expressed as a sum of adjoint products. The input `hswap`
is the two-copy swap identity for the conditional five-site purities.

The companion paper derives these two identities from AME marginal
conditions. That tensor derivation and the Haar second-moment formula are
not claimed as formalized here. In particular, no theorem below has
`IsAME` as its sole physical hypothesis.
-/

namespace AME113Results.ConditionalAntisymmetric

open Finset
open scoped BigOperators InnerProductSpace

noncomputable section

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The energy of a bilinear contraction after fixing its first argument.
For a coordinatewise bilinear contraction the second argument is the
complex conjugate of the desired unit vector. The theorem is stated for
every unit second vector, so this choice is included. -/
def contractionEnergy (A : ι → E →L[ℂ] F) (x : E) (y : F) : ℝ :=
  ∑ i, ‖⟪y, A i x⟫_ℂ‖ ^ 2

/-- A scalar sum of adjoint products fixes the total row energy.
This is the coordinate-free form of taking the partial trace of a Gram
operator on the tensor square. -/
theorem row_energy_of_scalar_gram (A : ι → E →L[ℂ] F) (c : ℝ)
    (hgram : (∑ i, (A i).adjoint.comp (A i)) =
      (c : ℂ) • ContinuousLinearMap.id ℂ E)
    (x : E) :
    (∑ i, ‖A i x‖ ^ 2) = c * ‖x‖ ^ 2 := by
  have h : (∑ i, ⟪A i x, A i x⟫_ℂ) = (c : ℂ) * ⟪x, x⟫_ℂ := by
    have he := congrArg (fun B : E →L[ℂ] E => ⟪x, B x⟫_ℂ) hgram
    simpa only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
      inner_sum, ContinuousLinearMap.adjoint_inner_right, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_right] using he
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hr
  simpa only [← RCLike.re_to_complex, inner_self_eq_norm_sq] using hr

/-- A unit product vector has Gram expectation between zero and the scalar
partial trace. This is the main operator inequality used in the paper. -/
theorem contraction_energy_bounds (A : ι → E →L[ℂ] F) (c : ℝ)
    (hgram : (∑ i, (A i).adjoint.comp (A i)) =
      (c : ℂ) • ContinuousLinearMap.id ℂ E)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ contractionEnergy A x y ∧ contractionEnergy A x y ≤ c := by
  constructor
  · exact sum_nonneg (fun i _ => sq_nonneg _)
  · have hcs (i : ι) : ‖⟪y, A i x⟫_ℂ‖ ≤ ‖A i x‖ := by
      simpa only [hy, one_mul] using norm_inner_le_norm y (A i x)
    have hsq (i : ι) : ‖⟪y, A i x⟫_ℂ‖ ^ 2 ≤ ‖A i x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcs i) 2
    calc
      contractionEnergy A x y ≤ ∑ i, ‖A i x‖ ^ 2 :=
        sum_le_sum (fun i _ => hsq i)
      _ = c := by rw [row_energy_of_scalar_gram A c hgram x, hx]; norm_num

/-- The ten-site antisymmetric swap sum giving the scalar partial trace.
The low-support and complementary-support overlaps are represented by
their exact rational values. -/
def scalarSwapCoefficient : ℚ :=
  ((∑ s ∈ range 6, (-1 : ℚ) ^ s * (Nat.choose 10 s : ℚ) * (3 / 3 ^ s)) +
    ∑ t ∈ range 5, (-1 : ℚ) ^ (10-t) * (Nat.choose 10 t : ℚ) / 3 ^ t) / 1024

theorem scalarSwapCoefficient_eq : scalarSwapCoefficient = 1 / 6912 := by
  norm_num [scalarSwapCoefficient, Finset.sum_range_succ, Nat.choose]

/-- The fixed contribution of cuts of size at most four and their complements. -/
theorem fixedPurityContribution_eq :
    (2 * ∑ s ∈ range 5, (-1 : ℚ) ^ s * (Nat.choose 10 s : ℚ) / 3 ^ s) =
      44 / 27 := by
  norm_num [Finset.sum_range_succ, Nat.choose]

theorem number_of_five_cuts : Nat.choose 10 5 = 252 := by decide

/-- Average normalized purity defect across the 252 five-site cuts. -/
def averageDefect (p : Fin 252 → ℝ) : ℝ :=
  (∑ j, (243 * p j - 1)) / 252

theorem averageDefect_eq (p : Fin 252 → ℝ) :
    averageDefect p = (243 * (∑ j, p j) - 252) / 252 := by
  simp [averageDefect, sum_sub_distrib, ← mul_sum]

/-- The exact swap identity converts the Gram energy to a mean purity defect. -/
theorem averageDefect_of_swap (p : Fin 252 → ℝ) (q : ℝ)
    (hswap : 1024 * q = 44 / 27 - ∑ j, p j) :
    averageDefect p = 4 / 7 - (6912 / 7) * q := by
  rw [averageDefect_eq]
  linarith

/-- The averaged purity-defect interval from the scalar Gram identity and
the two-copy swap identity. Neither identity is silently asserted for AME
states: both appear as explicit, checkable hypotheses. -/
theorem conditional_purity_interval (A : ι → E →L[ℂ] F)
    (hgram : (∑ i, (A i).adjoint.comp (A i)) =
      (1 / 6912 : ℂ) • ContinuousLinearMap.id ℂ E)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (p : Fin 252 → ℝ)
    (hswap : 1024 * contractionEnergy A x y = 44 / 27 - ∑ j, p j) :
    3 / 7 ≤ averageDefect p ∧ averageDefect p ≤ 4 / 7 := by
  have hg : (∑ i, (A i).adjoint.comp (A i)) =
      ((1 / 6912 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E := by
    simpa using hgram
  obtain ⟨hlo, hhi⟩ := contraction_energy_bounds A (1/6912) hg x y hx hy
  rw [averageDefect_of_swap p _ hswap]
  constructor <;> linarith

/-- Evaluation of the affine defect function at the Haar second moment.
The Haar integration theorem that supplies this moment is outside this
module's verified scope. -/
theorem mean_defect_at_second_moment :
    (4 / 7 - (6912 / 7) * (1 / 13824) : ℝ) = 1 / 2 := by norm_num

/-- The partial trace scalar on a three-dimensional logical space gives
trace 1/2304 and, after division by symmetric dimension six, moment 1/13824. -/
theorem trace_and_symmetric_moment :
    (3 * (1 / 6912) : ℚ) = 1 / 2304 ∧
    (3 * (1 / 6912) / 6 : ℚ) = 1 / 13824 := by norm_num

end

end AME113Results.ConditionalAntisymmetric
