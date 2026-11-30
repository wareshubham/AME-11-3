import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Largest-eigenvalue and impurity bounds for actual density matrices. -/

namespace AME113Results.ParentDensitySpectrum

open Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitian_purity_eigenvalues {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (Matrix.trace (M*M)).re = ∑ i, (hM.eigenvalues i)^2 := by
  let U := hM.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))
  have hs : M = Unitary.conjStarAlgAut ℂ _ U D := hM.spectral_theorem
  have hsq : M*M = Unitary.conjStarAlgAut ℂ _ U (D*D) := by
    rw [hs, ← map_mul]
  rw [hsq, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← pow_two, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem density_eigenvalues_sum {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (ht : Matrix.trace M = 1) : ∑ i, hM.1.eigenvalues i = 1 := by
  have h := hM.1.trace_eq_sum_eigenvalues
  rw [ht] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  exact h.symm

variable [Nonempty ι]

def topIndex {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : ι :=
  Classical.choose (exists_max_image univ hM.eigenvalues univ_nonempty)

theorem eigenvalue_le_top {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (i : ι) :
    hM.eigenvalues i ≤ hM.eigenvalues (topIndex hM) :=
  (Classical.choose_spec (exists_max_image univ hM.eigenvalues univ_nonempty)).2 i (mem_univ i)

def missRate {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : ℝ :=
  1 - hM.eigenvalues (topIndex hM)

def impurity (M : Matrix ι ι ℂ) : ℝ := 1 - (Matrix.trace (M*M)).re

theorem missRate_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (ht : Matrix.trace M = 1) : 0 ≤ missRate hM.1 := by
  have h := single_le_sum (s := univ) (f := hM.1.eigenvalues)
    (fun i _ => hM.eigenvalues_nonneg i) (mem_univ (topIndex hM.1))
  rw [density_eigenvalues_sum hM ht] at h
  exact sub_nonneg.mpr h

theorem missRate_le_one {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    missRate hM.1 ≤ 1 := by
  unfold missRate
  linarith [hM.eigenvalues_nonneg (topIndex hM.1)]

/-- Purity is bounded above by the largest eigenvalue. -/
theorem impurity_ge_missRate {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (ht : Matrix.trace M = 1) : missRate hM.1 ≤ impurity M := by
  have hp (i : ι) : (hM.1.eigenvalues i)^2 ≤
      hM.1.eigenvalues (topIndex hM.1) * hM.1.eigenvalues i := by
    have h := mul_le_mul_of_nonneg_right (eigenvalue_le_top hM.1 i) (hM.eigenvalues_nonneg i)
    nlinarith
  have h := sum_le_sum (s := univ) fun i _ => hp i
  rw [← mul_sum, density_eigenvalues_sum hM ht, mul_one] at h
  unfold missRate impurity
  rw [hermitian_purity_eigenvalues hM.1]
  linarith

/-- Concentrating the remaining eigenvalue mass bounds the impurity from below. -/
theorem impurity_ge_quadratic {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (ht : Matrix.trace M = 1) :
    2 * missRate hM.1 * (1-missRate hM.1) ≤ impurity M := by
  let i := topIndex hM.1
  have hrem : (∑ j ∈ univ.erase i, hM.1.eigenvalues j) = 1-hM.1.eigenvalues i := by
    have h := sum_erase_add (s := univ) (f := hM.1.eigenvalues) (mem_univ i)
    rw [density_eigenvalues_sum hM ht] at h
    linarith
  have hsq := sum_sq_le_sq_sum_of_nonneg (s := univ.erase i)
    (f := hM.1.eigenvalues) (fun j _ => hM.eigenvalues_nonneg j)
  rw [hrem] at hsq
  have hall := sum_erase_add (s := univ) (f := fun j => (hM.1.eigenvalues j)^2) (mem_univ i)
  unfold missRate impurity
  rw [hermitian_purity_eigenvalues hM.1]
  change 2*(1-hM.1.eigenvalues i)*(1-(1-hM.1.eigenvalues i)) ≤ _
  nlinarith

end

end AME113Results.ParentDensitySpectrum
