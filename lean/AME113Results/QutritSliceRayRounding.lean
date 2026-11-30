import AME113Results.QutritSliceRounding
import AME113Results.QutritRayDistance

/-! The coordinate slice estimate converted to exact operator-norm ray bounds. -/

namespace AME113Results.QutritSliceRayRounding

open Finset QutritSliceRounding QutritRayDistance QutritTopRay
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

def cycle : Equiv.Perm (Fin 3) where
  toFun j := ![1,2,0] j
  invFun j := ![2,0,1] j
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

def column (A : Fin 3 → Fin 3 → ℂ) (j : Fin 3) : QutritVector :=
  WithLp.toLp 2 (fun i => A i j)

theorem column_norm (A : Fin 3 → Fin 3 → ℂ)
    (hunit : ∀ j, ∑ i, ‖A i j‖^2 = 1) (j : Fin 3) : ‖column A j‖ = 1 := by
  have h : ‖column A j‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact hunit j
  nlinarith [norm_nonneg (column A j)]

/-- In one orientation the whole row matches a cyclic permutation of the
coordinate rays with the exact `11 v` constant. -/
theorem oriented_slice_ray_bounds (A : Fin 3 → Fin 3 → ℂ) (v : ℝ)
    (hv : 0 ≤ v) (hsmall : v ≤ 1/1000)
    (hunit : ∀ j, ∑ i, ‖A i j‖^2 = 1)
    (hdiag : ∀ j, ‖A j j‖ ≤ 2*v)
    (horth : ∀ j k, j ≠ k → ‖∑ i, star (A i j) * A i k‖ ≤ v)
    (horient : ‖A 2 0‖ ≤ ‖A 1 0‖) :
    ∀ j, ‖ray (column A j)-coordinateRay (cycle j)‖ ≤ 11*v := by
  obtain ⟨h0,h1,h2⟩ := oriented_slice_transverse_bounds A v hv hsmall hunit hdiag horth horient
  intro j
  apply ray_distance_le _ (column_norm A hunit j) _ (11*v) (by positivity)
  have hu := hunit j
  fin_cases j <;> simp only [Fin.sum_univ_three] at hu
  · change 1-‖A 1 0‖^2 ≤ (11*v)^2
    change ‖A 0 0‖^2+‖A 1 0‖^2+‖A 2 0‖^2 = 1 at hu
    nlinarith
  · change 1-‖A 2 1‖^2 ≤ (11*v)^2
    change ‖A 0 1‖^2+‖A 1 1‖^2+‖A 2 1‖^2 = 1 at hu
    nlinarith
  · change 1-‖A 0 2‖^2 ≤ (11*v)^2
    change ‖A 0 2‖^2+‖A 1 2‖^2+‖A 2 2‖^2 = 1 at hu
    nlinarith

end
end AME113Results.QutritSliceRayRounding
