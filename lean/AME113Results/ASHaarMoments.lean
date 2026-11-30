import AME113Results.ASPartialTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-!
# Fourth moments of a unitary-invariant probability on the complex unit sphere

The invariance hypothesis is the defining geometric invariance of spherical
Haar probability, not a fourth-moment certificate.
-/

namespace AME113Results.AS

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open Finset MeasureTheory
open scoped BigOperators Matrix

noncomputable section

abbrev LogicalSpace := EuclideanSpace ℂ (Fin 3)
abbrev LogicalMatrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev LogicalPair := Fin 3 × Fin 3

/-- A probability on the actual complex unit sphere, invariant under all
unitary coordinate changes. Probability normalization is supplied by the
standard `IsProbabilityMeasure` instance. -/
def IsSphereHaar (μ : Measure LogicalSpace) : Prop :=
  (∀ᵐ x ∂μ, ‖x‖ = 1) ∧
    ∀ U : LogicalMatrix, Uᴴ*U=1 →
      Measure.map (fun x : LogicalSpace => Matrix.toEuclideanLin U x) μ = μ

def fourthMonomial (p q : LogicalPair) (x : LogicalSpace) : ℂ :=
  (x p.1 * star (x p.2)) * (x q.1 * star (x q.2))

def fourthMoment (μ : Measure LogicalSpace) (p q : LogicalPair) : ℂ :=
  ∫ x, fourthMonomial p q x ∂μ

theorem continuous_fourthMonomial (p q : LogicalPair) : Continuous (fourthMonomial p q) := by
  unfold fourthMonomial
  fun_prop

theorem fourthMonomial_integrable {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (p q : LogicalPair) : Integrable (fourthMonomial p q) μ := by
  apply (integrable_const (1 : ℝ)).mono' (continuous_fourthMonomial p q).aestronglyMeasurable
  filter_upwards [hμ.1] with x hx
  have hb (i : Fin 3) : ‖x i‖ ≤ 1 := (PiLp.norm_apply_le x i).trans_eq hx
  simp only [fourthMonomial, norm_mul, norm_star]
  have hp := mul_le_one₀ (hb p.1) (norm_nonneg (x p.2)) (hb p.2)
  have hq := mul_le_one₀ (hb q.1) (norm_nonneg (x q.2)) (hb q.2)
  exact mul_le_one₀ hp
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hq

theorem sphere_integral_invariant {μ : Measure LogicalSpace} (hμ : IsSphereHaar μ)
    (U : LogicalMatrix) (hU : Uᴴ*U=1) (f : LogicalSpace → ℂ) (hf : Continuous f) :
    (∫ x, f (Matrix.toEuclideanLin U x) ∂μ) = ∫ x, f x ∂μ := by
  have hmeas : Measurable (fun x : LogicalSpace => Matrix.toEuclideanLin U x) :=
    (Matrix.toEuclideanLin U).continuous_of_finiteDimensional.measurable
  calc
    _ = ∫ x, f x ∂Measure.map (fun x : LogicalSpace => Matrix.toEuclideanLin U x) μ :=
      (integral_map hmeas.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [hμ.2 U hU]

theorem integral_fourth_combination {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (C : LogicalPair → LogicalPair → ℂ) :
    (∫ x, ∑ p : LogicalPair, ∑ q : LogicalPair, C p q * fourthMonomial p q x ∂μ) =
      ∑ p : LogicalPair, ∑ q : LogicalPair, C p q * fourthMoment μ p q := by
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro p _
    rw [integral_finsetSum]
    · simp only [integral_const_mul, fourthMoment]
    · intro q _
      exact (fourthMonomial_integrable hμ p q).const_mul _
  · intro p _
    exact integrable_finsetSum _ fun q _ => (fourthMonomial_integrable hμ p q).const_mul _

theorem transformed_pair (U : LogicalMatrix) (a b : Fin 3) (x : LogicalSpace) :
    (Matrix.toEuclideanLin U x) a * star ((Matrix.toEuclideanLin U x) b) =
      ∑ p : LogicalPair, (U a p.1 * star (U b p.2)) * (x p.1 * star (x p.2)) := by
  change (∑ i, U a i * x i) * star (∑ j, U b j * x j) = _
  rw [Fintype.sum_prod_type]
  simp only [star_sum, star_mul, sum_mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Tensor-coordinate covariance of the fourth moment, derived by change of
variables in the invariant probability measure. -/
theorem fourthMoment_unitary {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (U : LogicalMatrix) (hU : Uᴴ*U=1) (a b c d : Fin 3) :
    fourthMoment μ (a,b) (c,d) =
      ∑ p : LogicalPair, ∑ q : LogicalPair,
        ((U a p.1 * star (U b p.2)) * (U c q.1 * star (U d q.2))) *
          fourthMoment μ p q := by
  rw [← integral_fourth_combination hμ]
  unfold fourthMoment
  rw [← sphere_integral_invariant hμ U hU (fourthMonomial (a,b) (c,d))
    (continuous_fourthMonomial _ _)]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold fourthMonomial
  rw [transformed_pair, transformed_pair, sum_mul_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

def phaseEntry (k i : Fin 3) : ℂ := if i=k then Complex.I else 1

def phaseMatrix (k : Fin 3) : LogicalMatrix := Matrix.diagonal (phaseEntry k)

theorem phaseMatrix_unitary (k : Fin 3) : (phaseMatrix k)ᴴ * phaseMatrix k = 1 := by
  simp only [phaseMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hik : i=k <;> simp [phaseEntry, hik]
  · simp [hij]

def phaseFactor (a b c d k : Fin 3) : ℂ :=
  (phaseEntry k a * star (phaseEntry k b)) *
    (phaseEntry k c * star (phaseEntry k d))

theorem fourthMoment_phase {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (a b c d k : Fin 3) :
    fourthMoment μ (a,b) (c,d) = phaseFactor a b c d k * fourthMoment μ (a,b) (c,d) := by
  have h := fourthMoment_unitary hμ (phaseMatrix k) (phaseMatrix_unitary k) a b c d
  simpa [phaseMatrix, Matrix.diagonal_apply, Fintype.sum_prod_type, phaseFactor,
    apply_ite, mul_ite, ite_mul, mul_assoc] using h

private theorem unbalanced_phase (a b c d : Fin 3)
    (h : ¬((a=b ∧ c=d) ∨ (a=d ∧ c=b))) :
    ∃ k : Fin 3, phaseFactor a b c d k ≠ 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num at h <;>
    solve
    | (refine ⟨0, ?_⟩; norm_num [phaseFactor, phaseEntry, Complex.ext_iff])
    | (refine ⟨1, ?_⟩; norm_num [phaseFactor, phaseEntry, Complex.ext_iff])

/-- Phase invariance kills every unbalanced fourth moment. -/
theorem fourthMoment_unbalanced {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (a b c d : Fin 3)
    (h : ¬((a=b ∧ c=d) ∨ (a=d ∧ c=b))) :
    fourthMoment μ (a,b) (c,d) = 0 := by
  obtain ⟨k,hk⟩ := unbalanced_phase a b c d h
  have he := fourthMoment_phase hμ a b c d k
  have hz : (phaseFactor a b c d k - 1) * fourthMoment μ (a,b) (c,d) = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hk)

theorem fourthMoment_cross (μ : Measure LogicalSpace) (a b : Fin 3) :
    fourthMoment μ (a,b) (b,a) = fourthMoment μ (a,a) (b,b) := by
  apply integral_congr_ae
  filter_upwards [] with x
  unfold fourthMonomial
  ring

theorem fourthMoment_swap (μ : Measure LogicalSpace) (p q : LogicalPair) :
    fourthMoment μ p q = fourthMoment μ q p := by
  apply integral_congr_ae
  filter_upwards [] with x
  unfold fourthMonomial
  ring

theorem fourthMoment_permutation {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (π : Equiv.Perm (Fin 3)) (a b c d : Fin 3) :
    fourthMoment μ (a,b) (c,d) = fourthMoment μ (π a,π b) (π c,π d) := by
  have hU : (π.permMatrix ℂ)ᴴ * π.permMatrix ℂ = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have h := sphere_integral_invariant hμ (π.permMatrix ℂ) hU
    (fourthMonomial (a,b) (c,d)) (continuous_fourthMonomial _ _)
  have he (x : LogicalSpace) :
      fourthMonomial (a,b) (c,d) (Matrix.toEuclideanLin (π.permMatrix ℂ) x) =
        fourthMonomial (π a,π b) (π c,π d) x := by
    have hh (i : Fin 3) : (Matrix.toEuclideanLin (π.permMatrix ℂ) x) i = x (π i) := by
      change ((π.permMatrix ℂ) *ᵥ x.ofLp) i = _
      rw [Matrix.permMatrix_mulVec]
      rfl
    simp only [fourthMonomial,hh]
  simp_rw [he] at h
  exact h.symm

def diagonalFourth (μ : Measure LogicalSpace) : ℂ := fourthMoment μ (0,0) (0,0)
def mixedFourth (μ : Measure LogicalSpace) : ℂ := fourthMoment μ (0,0) (1,1)

theorem fourthMoment_diagonal {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (a : Fin 3) :
    fourthMoment μ (a,a) (a,a) = diagonalFourth μ := by
  simpa [diagonalFourth] using fourthMoment_permutation hμ (Equiv.swap a 0) a a a a

theorem fourthMoment_two_diagonals {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (a b : Fin 3) (hab : a ≠ b) :
    fourthMoment μ (a,a) (b,b) = mixedFourth μ := by
  let π₁ : Equiv.Perm (Fin 3) := Equiv.swap a 0
  have ha : π₁ a = 0 := by simp [π₁]
  have hb : π₁ b ≠ 0 := by
    intro hn
    have he : π₁ b = π₁ a := hn.trans ha.symm
    exact hab (π₁.injective he).symm
  let π : Equiv.Perm (Fin 3) := (Equiv.swap (π₁ b) 1) * π₁
  have hpa : π a = 0 := by
    simp [π, Equiv.Perm.mul_apply, ha, Equiv.swap_apply_of_ne_of_ne, Ne.symm hb]
  have hpb : π b = 1 := by simp [π, Equiv.Perm.mul_apply]
  simpa [hpa,hpb,mixedFourth] using fourthMoment_permutation hμ π a a b b

theorem fourthMoment_shape {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (a b c d : Fin 3) :
    fourthMoment μ (a,b) (c,d) =
      if a=b ∧ c=d then (if a=c then diagonalFourth μ else mixedFourth μ)
      else if a=d ∧ c=b then mixedFourth μ else 0 := by
  split_ifs with hdiag hsame hcross
  · obtain ⟨rfl,rfl⟩ := hdiag
    subst c
    exact fourthMoment_diagonal hμ a
  · obtain ⟨rfl,rfl⟩ := hdiag
    exact fourthMoment_two_diagonals hμ a c hsame
  · obtain ⟨rfl,rfl⟩ := hcross
    rw [fourthMoment_cross]
    apply fourthMoment_two_diagonals hμ
    intro hab
    exact hdiag ⟨hab,hab.symm⟩
  · apply fourthMoment_unbalanced hμ
    exact not_or.mpr ⟨hdiag,hcross⟩

/-- Normalization of the sphere gives the first relation between the two
remaining fourth-moment parameters. -/
theorem fourthMoment_normalization {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) : 3 * diagonalFourth μ + 6 * mixedFourth μ = 1 := by
  have hi : (∫ x, ∑ i : Fin 3, ∑ j : Fin 3, fourthMonomial (i,i) (j,j) x ∂μ) =
      ∑ i : Fin 3, ∑ j : Fin 3, fourthMoment μ (i,i) (j,j) := by
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · rfl
      · intro j _
        exact fourthMonomial_integrable hμ _ _
    · intro i _
      exact integrable_finsetSum _ fun j _ => fourthMonomial_integrable hμ _ _
  have hp : (∫ x, ∑ i : Fin 3, ∑ j : Fin 3, fourthMonomial (i,i) (j,j) x ∂μ) = 1 := by
    calc
      _ = ∫ _x : LogicalSpace, (1 : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hμ.1] with x hx
        have hn : ∑ i : Fin 3, ‖x i‖^2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, hx]
          norm_num
        have hc : ∑ i : Fin 3, x i * star (x i) = (1 : ℂ) := by
          simp_rw [OpenQuantumProblem35.AME113.mul_star_self_eq]
          rw [← Complex.ofReal_sum, hn]
          norm_num
        simp only [fourthMonomial]
        rw [← sum_mul_sum, hc]
        norm_num
      _ = 1 := by simp
  rw [hi] at hp
  simp_rw [fourthMoment_shape hμ] at hp
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Fin.sum_univ_succ, h02, h12, h21] at hp
  linear_combination hp

def halfRoot : ℂ := (Real.sqrt 2 : ℂ) / 2

@[simp] theorem star_halfRoot : star halfRoot = halfRoot := by simp [halfRoot]

@[simp] theorem conj_halfRoot : (starRingEnd ℂ) halfRoot = halfRoot := star_halfRoot

theorem halfRoot_mul : halfRoot * halfRoot = (1/2 : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold halfRoot
  linear_combination hs / 4

def hadamard01 : LogicalMatrix :=
  !![halfRoot, halfRoot, 0; halfRoot, -halfRoot, 0; 0, 0, 1]

theorem hadamard01_unitary : hadamard01ᴴ * hadamard01 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard01, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, halfRoot_mul]

/-- A two-coordinate unitary rotation gives the second relation; this derives
the factor of two between diagonal and mixed fourth moments. -/
theorem fourthMoment_rotation {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) : diagonalFourth μ = 2 * mixedFourth μ := by
  have h := fourthMoment_unitary hμ hadamard01 hadamard01_unitary 0 0 0 0
  simp_rw [fourthMoment_shape hμ] at h
  norm_num [hadamard01, Fintype.sum_prod_type, Fin.sum_univ_succ, halfRoot_mul] at h
  linear_combination 2 * h

/-- The fourth moment of complex spherical Haar probability in dimension three. -/
theorem sphereHaar_fourthMoment {μ : Measure LogicalSpace} [IsProbabilityMeasure μ]
    (hμ : IsSphereHaar μ) (a b c d : Fin 3) :
    fourthMoment μ (a,b) (c,d) =
      ((if a=b ∧ c=d then 1 else 0) + (if a=d ∧ c=b then 1 else 0) : ℂ) / 12 := by
  have hn := fourthMoment_normalization hμ
  have hr := fourthMoment_rotation hμ
  have hd : diagonalFourth μ = (1/6 : ℂ) := by linear_combination hn / 6 + hr / 2
  have hm : mixedFourth μ = (1/12 : ℂ) := by linear_combination hn / 12 - hr / 4
  rw [fourthMoment_shape hμ, hd, hm]
  by_cases hdiag : a=b ∧ c=d
  · obtain ⟨rfl,rfl⟩ := hdiag
    by_cases hac : a=c
    · subst c
      norm_num
    · norm_num [hac, Ne.symm hac]
  · by_cases hcross : a=d ∧ c=b
    · simp only [if_neg hdiag, if_pos hcross]
      norm_num
    · simp only [if_neg hdiag, if_neg hcross]
      norm_num

end
end AME113Results.AS
