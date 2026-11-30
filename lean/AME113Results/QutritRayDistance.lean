import AME113Results.QutritTopRay
import AME113Results.QutritDeterminantZero

/-! Exact operator-norm control for a qutrit ray and a coordinate ray. -/

namespace AME113Results.QutritRayDistance

open Finset QutritTopRay
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

theorem traceless_three_square_bound (ev : Fin 3 → ℝ)
    (hsum : ∑ i, ev i = 0) (hprod : ∏ i, ev i = 0) (i : Fin 3) :
    (ev i)^2 ≤ (∑ j, (ev j)^2)/2 := by
  simp only [Fin.sum_univ_three, Fin.prod_univ_three] at hsum hprod ⊢
  have hz : ev 0 = 0 ∨ ev 1 = 0 ∨ ev 2 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact (mul_eq_zero.mp h).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr h)
  rcases hz with hz | hz | hz
  · have he : ev 2 = -ev 1 := by rw [hz] at hsum; linarith
    fin_cases i <;> simp_all
    nlinarith [sq_nonneg (ev 1)]
  · have he : ev 2 = -ev 0 := by rw [hz] at hsum; linarith
    fin_cases i <;> simp_all
    nlinarith [sq_nonneg (ev 0)]
  · have he : ev 1 = -ev 0 := by rw [hz] at hsum; linarith
    fin_cases i <;> simp_all
    nlinarith [sq_nonneg (ev 0)]

theorem norm_le_of_traceless_det_zero (Q : QutritMatrix) (hQ : Q.IsHermitian)
    (htrace : Matrix.trace Q = 0) (hdet : Matrix.det Q = 0) (t : ℝ) (ht : 0 ≤ t)
    (henergy : (Matrix.trace (Q*Q)).re ≤ 2*t^2) : ‖Q‖ ≤ t := by
  have hsum : ∑ i, hQ.eigenvalues i = 0 := by
    rw [hQ.trace_eq_sum_eigenvalues] at htrace
    have h := congrArg Complex.re htrace
    simpa using h
  have hprod : ∏ i, hQ.eigenvalues i = 0 := by
    rw [hQ.det_eq_prod_eigenvalues] at hdet
    have hr := congrArg Complex.re hdet
    simpa [Fin.prod_univ_three, RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.mul_im] using hr
  rw [trace_square_eigenvalues Q hQ] at henergy
  conv_lhs => rw [hQ.spectral_theorem]
  change ‖(hQ.eigenvectorUnitary : QutritMatrix) *
    Matrix.diagonal (fun i => (hQ.eigenvalues i : ℂ)) *
    (hQ.eigenvectorUnitary : QutritMatrix)ᴴ‖ ≤ t
  rw [norm_unitary_conjugate, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hb := traceless_three_square_bound hQ.eigenvalues hsum hprod i
  have hs : (hQ.eigenvalues i)^2 ≤ t^2 := by linarith
  exact (sq_le_sq₀ (abs_nonneg _) ht).mp (by simpa only [sq_abs] using hs)

def coordinateRay (i : Fin 3) : QutritMatrix :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

theorem trace_ray (u : QutritVector) :
    Matrix.trace (ray u) = (‖u‖^2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, ray, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  change u i * (starRingEnd ℂ) (u i) = (‖u i‖^2 : ℝ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem ray_idempotent (u : QutritVector) (hu : ‖u‖ = 1) : ray u * ray u = ray u := by
  have hn : ∑ k, u k * star (u k) = 1 := by
    have h := trace_ray u
    simpa only [hu, one_pow, Complex.ofReal_one, Matrix.trace, Matrix.diag, ray] using h
  ext i j
  change (∑ k, (u i * star (u k)) * (u k * star (u j))) = u i * star (u j)
  calc
    _ = u i * (∑ k, u k*star (u k)) * star (u j) := by
      simp only [mul_sum, sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [hn, mul_one]

theorem coordinateRay_hermitian (i : Fin 3) : (coordinateRay i)ᴴ = coordinateRay i := by
  simp [coordinateRay, Matrix.diagonal_conjTranspose]

theorem coordinateRay_idempotent (i : Fin 3) : coordinateRay i * coordinateRay i = coordinateRay i := by
  rw [coordinateRay, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

theorem coordinateRay_trace (i : Fin 3) : Matrix.trace (coordinateRay i) = 1 := by
  simp [coordinateRay, Matrix.trace_diagonal]

theorem ray_coordinate_overlap (u : QutritVector) (i : Fin 3) :
    Matrix.trace (ray u * coordinateRay i) = (‖u i‖^2 : ℝ) := by
  simp only [coordinateRay, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
    ray, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  change u i * (starRingEnd ℂ) (u i) = (‖u i‖^2 : ℝ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem ray_difference_det (u : QutritVector) (i : Fin 3) :
    Matrix.det (ray u-coordinateRay i) = 0 := by
  fin_cases i <;>
    simp [Matrix.det_fin_three, ray, coordinateRay, Matrix.diagonal] <;> ring

theorem ray_difference_trace_square (u : QutritVector) (hu : ‖u‖ = 1) (i : Fin 3) :
    (Matrix.trace ((ray u-coordinateRay i)*(ray u-coordinateRay i))).re =
      2*(1-‖u i‖^2) := by
  have hp : (ray u-coordinateRay i)*(ray u-coordinateRay i) =
      ray u*ray u - ray u*coordinateRay i - coordinateRay i*ray u +
        coordinateRay i*coordinateRay i := by noncomm_ring
  rw [hp, ray_idempotent u hu, coordinateRay_idempotent, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (coordinateRay i),
    ray_coordinate_overlap, coordinateRay_trace, trace_ray, hu]
  norm_num [← Complex.ofReal_pow]
  ring

/-- The exact rank-two spectral calculation turns transverse mass into the
operator-norm ray distance, without losing a factor in the constant. -/
theorem ray_distance_le (u : QutritVector) (hu : ‖u‖ = 1) (i : Fin 3)
    (t : ℝ) (ht : 0 ≤ t) (htransverse : 1-‖u i‖^2 ≤ t^2) :
    ‖ray u-coordinateRay i‖ ≤ t := by
  apply norm_le_of_traceless_det_zero (ray u-coordinateRay i)
    ((show (ray u).IsHermitian from ray_hermitian u).sub (coordinateRay_hermitian i))
  · rw [Matrix.trace_sub, trace_ray, coordinateRay_trace, hu]
    norm_num
  · exact ray_difference_det u i
  · exact ht
  · rw [ray_difference_trace_square u hu]
    linarith

end
end AME113Results.QutritRayDistance
