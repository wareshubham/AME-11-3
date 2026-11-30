import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-!
# Rank-one rounding of a positive trace-one qutrit block

The rank-one projector is constructed from an actual top eigenvector.  Its
operator-norm distance is bounded by the block's purity deficit, as required
for the quantum Latin array rounding step.
-/

namespace AME113Results.QutritTopRay

open Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

abbrev QutritMatrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev QutritVector := EuclideanSpace ℂ (Fin 3)

def ray (u : QutritVector) : QutritMatrix := fun i j => u i * star (u j)

theorem ray_hermitian (u : QutritVector) : (ray u)ᴴ = ray u := by
  ext i j
  simp [ray, Matrix.conjTranspose_apply, mul_comm]

theorem trace_unitary_conjugate (U : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    Matrix.trace ((U : QutritMatrix) * A * (U : QutritMatrix)ᴴ) = Matrix.trace A := by
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, one_mul]

theorem norm_unitary_conjugate (U : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    ‖(U : QutritMatrix) * A * (U : QutritMatrix)ᴴ‖ = ‖A‖ := by
  rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

theorem ray_eigenvector (Q : QutritMatrix) (hQ : Q.IsHermitian) (i : Fin 3) :
    ray (hQ.eigenvectorBasis i) =
      (hQ.eigenvectorUnitary : QutritMatrix) *
        Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0) *
        (hQ.eigenvectorUnitary : QutritMatrix)ᴴ := by
  ext j k
  simp [ray, Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply]

theorem trace_square_eigenvalues (Q : QutritMatrix) (hQ : Q.IsHermitian) :
    (Matrix.trace (Q*Q)).re = ∑ i, (hQ.eigenvalues i)^2 := by
  have hpoly : Q*Q = (hQ.eigenvectorUnitary : QutritMatrix) *
      Matrix.diagonal (fun i => ((hQ.eigenvalues i : ℂ)^2)) *
      (hQ.eigenvectorUnitary : QutritMatrix)ᴴ := by
    conv_lhs => rw [hQ.spectral_theorem]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, pow_two]

  rw [hpoly, trace_unitary_conjugate, Matrix.trace_diagonal]
  simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A positive trace-one qutrit block admits an actual unit top eigenvector
whose rank-one projector is within its purity deficit in operator norm. -/
theorem exists_top_ray (Q : QutritMatrix) (hQ : Q.PosSemidef)
    (htrace : Matrix.trace Q = 1) :
    ∃ u : QutritVector, ‖u‖ = 1 ∧
      ‖Q-ray u‖ ≤ 1-(Matrix.trace (Q*Q)).re := by
  let ev := hQ.isHermitian.eigenvalues
  obtain ⟨i, -, hi⟩ := exists_max_image univ ev (by simp)
  have hmax (j : Fin 3) : ev j ≤ ev i := hi j (mem_univ _)
  have hpos (j : Fin 3) : 0 ≤ ev j := hQ.eigenvalues_nonneg j
  have hsum : ∑ j, ev j = 1 := by
    have h := congrArg Complex.re htrace
    rw [hQ.isHermitian.trace_eq_sum_eigenvalues] at h
    simpa [ev] using h
  have hle (j : Fin 3) : ev j ≤ 1 := by
    rw [← hsum]
    exact single_le_sum (fun k _ => hpos k) (mem_univ _)
  have htail (j : Fin 3) (hji : j ≠ i) : ev j ≤ 1-ev i := by
    have hsum2 : ev j + ev i ≤ ∑ k, ev k := by
      calc
        _ = ∑ k ∈ ({j,i} : Finset (Fin 3)), ev k := by simp [hji]
        _ ≤ ∑ k, ev k := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun k _ _ => hpos k)
    rw [hsum] at hsum2
    linarith
  have hpur : ∑ j, (ev j)^2 ≤ ev i := by
    calc
      _ ≤ ∑ j, ev i * ev j := sum_le_sum fun j _ => by
        nlinarith [mul_nonneg (hpos j) (sub_nonneg.mpr (hmax j))]
      _ = ev i := by rw [← mul_sum, hsum, mul_one]
  let u := hQ.isHermitian.eigenvectorBasis i
  refine ⟨u, hQ.isHermitian.eigenvectorBasis.orthonormal.1 i, ?_⟩
  have he : Q-ray u =
      (hQ.isHermitian.eigenvectorUnitary : QutritMatrix) *
        Matrix.diagonal (fun j => (ev j : ℂ) - if j = i then 1 else 0) *
        (hQ.isHermitian.eigenvectorUnitary : QutritMatrix)ᴴ := by
    rw [show u = hQ.isHermitian.eigenvectorBasis i from rfl, ray_eigenvector]
    conv_lhs => lhs; rw [hQ.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rfl
  have hn : ‖Q-ray u‖ ≤ 1-ev i := by
    rw [he, norm_unitary_conjugate, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hle i))).mpr
    intro j
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonpos (sub_nonpos.mpr (hle i))]
      linarith
    · simp only [if_neg hji, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hpos j)]
      exact htail j hji
  rw [trace_square_eigenvalues Q hQ.isHermitian]
  exact hn.trans (sub_le_sub_left hpur 1)

end
end AME113Results.QutritTopRay
