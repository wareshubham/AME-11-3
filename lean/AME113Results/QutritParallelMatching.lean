import AME113Results.QutritLineRounding
import AME113Results.QutritSliceMatching

/-! Nearby parallel quantum Latin lines have a single quantitative ray matching. -/

namespace AME113Results.QutritParallelMatching

open QutritTopRay QutritRayGeometry QutritRayDistance QutritLineRounding
open QutritSliceMatching QutritSliceRayRounding Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-- Two rows of a quantum Latin slice match in projector operator norm
within `12 v`, with all hypotheses stated on the actual three unit vectors. -/
theorem parallel_line_matching (r s : Fin 3 → QutritVector) (v : ℝ)
    (hr : ∀ j, ‖r j‖ = 1) (hs : ∀ j, ‖s j‖ = 1)
    (hv : 0 ≤ v) (hsmall : v ≤ 1/1000)
    (hgramr : ‖(∑ j, ray (r j))-1‖ ≤ v)
    (hgrams : ‖(∑ j, ray (s j))-1‖ ≤ v)
    (hcolumn : ∀ j, ‖⟪r j,s j⟫_ℂ‖ ≤ v) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ j, ‖ray (s j)-ray (r (σ j))‖ ≤ 12*v := by
  obtain ⟨U,hU⟩ := line_polar_rounding r v hr hv (by linarith) hgramr
  let A : Fin 3 → Fin 3 → ℂ := fun i j => act (U : QutritMatrix)ᴴ (s j) i
  have hu (j : Fin 3) : ‖act (U : QutritMatrix)ᴴ (s j)‖ = 1 := by
    exact (act_norm_unitary (star U) (s j)).trans (hs j)
  have hunit (j : Fin 3) : ∑ i, ‖A i j‖^2 = 1 := by
    have h := congrArg (fun t : ℝ => t^2) (hu j)
    simpa only [EuclideanSpace.norm_sq_eq,one_pow] using h
  have hdiag (j : Fin 3) : ‖A j j‖ ≤ 2*v := by
    let e := act (U : QutritMatrix) (basisVector j)
    have he : A j j = ⟪e,s j⟫_ℂ := by
      rw [act_inner_adjoint,inner_basisVector]
    have hd : ‖e-r j‖ ≤ v := by simpa only [norm_sub_rev] using (hU j).1
    have hb : ‖⟪e-r j,s j⟫_ℂ‖ ≤ v := by
      have hn := norm_inner_le_norm (𝕜 := ℂ) (e-r j) (s j)
      rw [hs j,mul_one] at hn
      exact hn.trans hd
    have hh : ⟪e,s j⟫_ℂ = ⟪r j,s j⟫_ℂ+⟪e-r j,s j⟫_ℂ := by rw [inner_sub_left]; ring
    rw [he,hh]
    have ht := norm_add_le ⟪r j,s j⟫_ℂ ⟪e-r j,s j⟫_ℂ
    linarith [hcolumn j]
  have horth (j k : Fin 3) (hjk : j ≠ k) :
      ‖∑ i, star (A i j)*A i k‖ ≤ v := by
    have he : (∑ i, star (A i j)*A i k) =
        ⟪act (U : QutritMatrix)ᴴ (s j),act (U : QutritMatrix)ᴴ (s k)⟫_ℂ := by
      simp only [PiLp.inner_apply,RCLike.inner_apply']
      rfl
    rw [he]
    change ‖⟪act (↑(star U)) (s j),act (↑(star U)) (s k)⟫_ℂ‖ ≤ v
    rw [act_inner_unitary]
    exact line_overlap_bound s v hgrams j k hjk
  obtain ⟨σ,hσ⟩ := slice_ray_matching A v hv hsmall hunit hdiag horth
  refine ⟨σ,?_⟩
  intro j
  have he : column A j = act (U : QutritMatrix)ᴴ (s j) := rfl
  have hcancel : act (U : QutritMatrix) (column A j) = s j := by
    have hUU : (U : QutritMatrix)*(U : QutritMatrix)ᴴ = 1 := Unitary.coe_mul_star_self U
    rw [he,act_mul,hUU,act_one]
  have hc : ‖ray (s j)-ray (act (U : QutritMatrix) (basisVector (σ j)))‖ ≤ 11*v := by
    rw [← hcancel,ray_distance_unitary,ray_basisVector]
    exact hσ j
  have hb : ‖ray (act (U : QutritMatrix) (basisVector (σ j)))-ray (r (σ j))‖ ≤ v := by
    simpa only [norm_sub_rev] using (hU (σ j)).2
  have ht : ‖ray (s j)-ray (r (σ j))‖ ≤
      ‖ray (s j)-ray (act (U : QutritMatrix) (basisVector (σ j)))‖+
      ‖ray (act (U : QutritMatrix) (basisVector (σ j)))-ray (r (σ j))‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (ray (s j)-ray (act (U : QutritMatrix) (basisVector (σ j))))
        (ray (act (U : QutritMatrix) (basisVector (σ j)))-ray (r (σ j)))
  linarith

end
end AME113Results.QutritParallelMatching
