import AME113Results.QutritSliceRayRounding

/-! Both orientations of the qutrit slice give an actual permutation matching. -/

namespace AME113Results.QutritSliceMatching

open Finset QutritTopRay QutritSliceRounding QutritRayDistance QutritSliceRayRounding
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

def flip : Equiv.Perm (Fin 3) where
  toFun j := ![0,2,1] j
  invFun j := ![0,2,1] j
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- The slice matching is proved for both orientations, with the exact
`11 v` operator-norm constant and a single permutation for all three rays. -/
theorem slice_ray_matching (A : Fin 3 → Fin 3 → ℂ) (v : ℝ)
    (hv : 0 ≤ v) (hsmall : v ≤ 1/1000)
    (hunit : ∀ j, ∑ i, ‖A i j‖^2 = 1)
    (hdiag : ∀ j, ‖A j j‖ ≤ 2*v)
    (horth : ∀ j k, j ≠ k → ‖∑ i, star (A i j) * A i k‖ ≤ v) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ j,
      ‖ray (column A j)-coordinateRay (σ j)‖ ≤ 11*v := by
  by_cases h : ‖A 2 0‖ ≤ ‖A 1 0‖
  · exact ⟨cycle,oriented_slice_ray_bounds A v hv hsmall hunit hdiag horth h⟩
  let C : Fin 3 → Fin 3 → ℂ := fun i j => A (flip i) (flip j)
  have hcunit (j : Fin 3) : ∑ i, ‖C i j‖^2 = 1 := by
    change (∑ i, ‖A (flip i) (flip j)‖^2) = 1
    rw [Equiv.sum_comp flip (fun i => ‖A i (flip j)‖^2)]
    exact hunit (flip j)
  have hcdiag (j : Fin 3) : ‖C j j‖ ≤ 2*v := hdiag (flip j)
  have hcorth (j k : Fin 3) (hjk : j ≠ k) :
      ‖∑ i, star (C i j)*C i k‖ ≤ v := by
    change ‖∑ i, star (A (flip i) (flip j))*A (flip i) (flip k)‖ ≤ v
    rw [Equiv.sum_comp flip (fun i => star (A i (flip j))*A i (flip k))]
    exact horth _ _ (fun he => hjk (flip.injective he))
  have hcorient : ‖C 2 0‖ ≤ ‖C 1 0‖ := (le_of_not_ge h)
  obtain ⟨h0,h1,h2⟩ := oriented_slice_transverse_bounds C v hv hsmall hcunit hcdiag hcorth hcorient
  change ‖A 0 0‖^2+‖A 1 0‖^2 ≤ 121*v^2 at h0
  change ‖A 0 2‖^2+‖A 2 2‖^2 ≤ 121*v^2 at h1
  change ‖A 2 1‖^2+‖A 1 1‖^2 ≤ 121*v^2 at h2
  refine ⟨cycle.symm,?_⟩
  intro j
  apply ray_distance_le _ (column_norm A hunit j) _ (11*v) (by positivity)
  have hu := hunit j
  fin_cases j <;> simp only [Fin.sum_univ_three] at hu
  · change 1-‖A 2 0‖^2 ≤ (11*v)^2
    change ‖A 0 0‖^2+‖A 1 0‖^2+‖A 2 0‖^2 = 1 at hu
    nlinarith
  · change 1-‖A 0 1‖^2 ≤ (11*v)^2
    change ‖A 0 1‖^2+‖A 1 1‖^2+‖A 2 1‖^2 = 1 at hu
    nlinarith
  · change 1-‖A 1 2‖^2 ≤ (11*v)^2
    change ‖A 0 2‖^2+‖A 1 2‖^2+‖A 2 2‖^2 = 1 at hu
    nlinarith

end
end AME113Results.QutritSliceMatching
