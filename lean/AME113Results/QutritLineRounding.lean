import AME113Results.QutritRayGeometry
import AME113Results.QutritPolarRounding

/-! Actual Gram control and polar rounding of a line of three unit qutrit rays. -/

namespace AME113Results.QutritLineRounding

open QutritTopRay QutritRayGeometry QutritPolarRounding Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

def lineMatrix (u : Fin 3 → QutritVector) : QutritMatrix := fun i j => u j i

@[simp] theorem lineMatrix_action (u : Fin 3 → QutritVector) (j : Fin 3) :
    act (lineMatrix u) (basisVector j) = u j := by
  apply PiLp.ext
  intro i
  exact act_basisVector (lineMatrix u) j i

theorem lineMatrix_outer (u : Fin 3 → QutritVector) :
    lineMatrix u*(lineMatrix u)ᴴ = ∑ j, ray (u j) := by
  ext a b
  simp [lineMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,ray,Matrix.sum_apply]

theorem lineMatrix_pair (u : Fin 3 → QutritVector) (j k : Fin 3) :
    ((lineMatrix u)ᴴ*lineMatrix u) j k = ⟪u j,u k⟫_ℂ := by
  simp [lineMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    PiLp.inner_apply,mul_comm]

/-- A near resolution of identity bounds every pair overlap on the line. -/
theorem line_overlap_bound (u : Fin 3 → QutritVector) (v : ℝ)
    (hgram : ‖(∑ j, ray (u j))-1‖ ≤ v) (j k : Fin 3) (hjk : j ≠ k) :
    ‖⟪u j,u k⟫_ℂ‖ ≤ v := by
  have hg : ‖(lineMatrix u)ᴴ*lineMatrix u-1‖ ≤ v := by
    rw [gram_norm_difference,lineMatrix_outer]
    exact hgram
  have he : ((lineMatrix u)ᴴ*lineMatrix u-1) j k = ⟪u j,u k⟫_ℂ := by
    simp [lineMatrix_pair,hjk]
  rw [← he]
  exact (entry_norm_le _ _ _).trans hg

/-- Polar orthonormalization gives vector and projector distance at most `v`
for each of the three original columns. -/
theorem line_polar_rounding (u : Fin 3 → QutritVector) (v : ℝ)
    (hu : ∀ j, ‖u j‖ = 1) (hv : 0 ≤ v) (hsmall : v < 1)
    (hgram : ‖(∑ j, ray (u j))-1‖ ≤ v) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ, ∀ j,
      ‖u j-act (U : QutritMatrix) (basisVector j)‖ ≤ v ∧
      ‖ray (u j)-ray (act (U : QutritMatrix) (basisVector j))‖ ≤ v := by
  have hM : ‖lineMatrix u*(lineMatrix u)ᴴ-1‖ ≤ v := by
    rw [lineMatrix_outer]
    exact hgram
  obtain ⟨U,hU⟩ := exists_unitary_near (lineMatrix u) v hv hsmall hM
  refine ⟨U,?_⟩
  intro j
  have hd : ‖u j-act (U : QutritMatrix) (basisVector j)‖ ≤ v := by
    rw [← lineMatrix_action u j,← act_sub_matrix]
    have h := act_norm_le (lineMatrix u-(U : QutritMatrix)) (basisVector j)
    simpa using h.trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
  refine ⟨hd,(ray_distance_le_vector_distance _ _ (hu j) ?_).trans hd⟩
  rw [act_norm_unitary,basisVector_norm]

/-- Positive trace-one blocks on a line summing to identity yield a near
resolution of identity after individual rank-one rounding. -/
theorem rays_sum_error (Q : Fin 3 → QutritMatrix) (u : Fin 3 → QutritVector)
    (d : Fin 3 → ℝ) (hQ : ∑ j, Q j = 1)
    (hd : ∀ j, ‖Q j-ray (u j)‖ ≤ d j) :
    ‖(∑ j, ray (u j))-1‖ ≤ ∑ j, d j := by
  rw [← hQ,← sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖ray (u j)-Q j‖ := norm_sum_le _ _
    _ ≤ _ := sum_le_sum fun j _ => by simpa only [norm_sub_rev] using hd j

end
end AME113Results.QutritLineRounding
