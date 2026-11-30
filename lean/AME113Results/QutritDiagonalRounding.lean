import AME113Results.QutritClockBands

/-! Clock-spectrum matrices which nearly commute with the clock round to
nontrivial diagonal Weyl matrices, with an actual operator-norm estimate. -/
namespace AME113Results.QutritDiagonalRounding

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

theorem diagonal_residual (W : QutritMatrix) (j : Fin 3) :
    act W (basisVector j)-(W j j) • basisVector j =
      act (W-Matrix.diagonal (fun i => W i i)) (basisVector j) := by
  rw [act_sub_matrix,act_diagonal_basisVector]

theorem exists_root_diagonal {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hcomm : ‖clock ζ*W-W*clock ζ‖ ≤ μ) :
    ∃ p : Fin 3 → Fin 3,
      ‖W-Matrix.diagonal (fun j => ζ^(p j).val)‖ ≤ 2*μ := by
  have hb : ‖W-Matrix.diagonal (fun i => W i i)‖ ≤ μ := by
    have h := (band_error hζ W 0 hμ (by simpa using hcomm)).2
    rwa [band_zero] at h
  have hex (j : Fin 3) : ∃ k : Fin 3, ‖ζ^k.val-W j j‖ ≤ μ := by
    obtain ⟨k,hk⟩ := exists_near_cube_root hW (basisVector j) (basisVector_norm j) (W j j)
    rw [diagonal_residual] at hk
    refine ⟨k,hk.trans ?_⟩
    exact (act_norm_le _ _).trans (by simpa using hb)
  choose p hp using hex
  refine ⟨p,?_⟩
  have hd : ‖Matrix.diagonal (fun i => W i i)-
      Matrix.diagonal (fun j => ζ^(p j).val)‖ ≤ μ := by
    rw [Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hμ).mpr
    intro i
    simpa only [Pi.sub_apply,norm_sub_rev] using hp i
  have ht := dist_triangle W (Matrix.diagonal (fun i => W i i))
    (Matrix.diagonal (fun j => ζ^(p j).val))
  simp only [dist_eq_norm] at ht
  exact ht.trans (by linarith)

theorem rounded_diagonal_injective {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W)
    (p : Fin 3 → Fin 3) {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1/290)
    (hp : ‖W-Matrix.diagonal (fun j => ζ^(p j).val)‖ ≤ 2*μ) :
    Function.Injective p := by
  classical
  apply (Finite.injective_iff_surjective).mpr
  intro k
  obtain ⟨u,hu,he⟩ := exists_clock_eigenvector hW k
  let D := Matrix.diagonal (fun j => ζ^(p j).val)
  have hex : ∃ j : Fin 3, ‖ζ^(p j).val-ζ^k.val‖ ≤ ‖act D u-(ζ^k.val) • u‖ := by
    simpa only [Matrix.UnitaryGroup.one_val,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
      using exists_near_eigenvalue (1 : Matrix.unitaryGroup (Fin 3) ℂ)
        (fun j => ζ^(p j).val) u hu (ζ^k.val)
  obtain ⟨j,hj⟩ := hex
  have hb : ‖act D u-(ζ^k.val) • u‖ ≤ 2*μ := by
    rw [← he,← act_sub_matrix]
    exact (act_norm_le (D-W) u).trans (by simpa only [hu,mul_one,norm_sub_rev] using hp)
  refine ⟨j,?_⟩
  by_contra hjk
  have hs := cube_root_separation hζ (p j) k hjk
  have hn := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 2*μ by positivity)).mpr (hj.trans hb)
  have hm := (sq_le_sq₀ hμ (by norm_num : (0 : ℝ) ≤ 1/290)).mpr hsmall.le
  nlinarith

theorem exists_diagonal_weyl_rounding {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W)
    {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1/290)
    (hcomm : ‖clock ζ*W-W*clock ζ‖ ≤ μ) :
    ∃ c b : Trit, b ≠ 0 ∧ ‖W-(ternaryCharacter ζ c) • weyl ζ (0,b)‖ ≤ 2*μ := by
  obtain ⟨p,hp⟩ := exists_root_diagonal hζ hW hμ hcomm
  obtain ⟨c,b,hb,he⟩ := root_diagonal_eq_weyl hζ.pow_eq_one p
    (rounded_diagonal_injective hζ hW p hμ hsmall hp)
  exact ⟨c,b,hb,he ▸ hp⟩

end
end AME113Results.QutritDiagonalRounding
