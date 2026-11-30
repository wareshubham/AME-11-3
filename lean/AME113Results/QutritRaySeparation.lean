import AME113Results.QutritRayGeometry

/-! Quantitative separation of approximately orthogonal qutrit rays. -/

namespace AME113Results.QutritRaySeparation

open QutritTopRay QutritRayGeometry Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

theorem act_ray (u v : QutritVector) : act (ray u) v = ⟪u,v⟫_ℂ • u := by
  apply PiLp.ext
  intro i
  simp only [act,Matrix.mulVec,dotProduct,ray,PiLp.smul_apply,
    PiLp.inner_apply,RCLike.inner_apply',smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  change u i*(starRingEnd ℂ) (u j)*v j = (starRingEnd ℂ) (u j)*v j*u i
  ring

/-- Acting on one defining unit vector yields the sharp lower bound
for the operator distance between the two rank-one projections. -/
theorem transverse_le_ray_distance (u v : QutritVector)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1-‖⟪u,v⟫_ℂ‖^2 ≤ ‖ray u-ray v‖^2 := by
  have he : act (ray u-ray v) u = u-⟪v,u⟫_ℂ • v := by
    rw [act_sub_matrix,act_ray,act_ray,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  have hs : ‖u-⟪v,u⟫_ℂ • v‖^2 = 1-‖⟪u,v⟫_ℂ‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),hu,norm_smul,hv,mul_one,inner_smul_right]
    have hc : (⟪v,u⟫_ℂ*⟪u,v⟫_ℂ).re = ‖⟪u,v⟫_ℂ‖^2 := by
      rw [← inner_conj_symm (𝕜 := ℂ) v u]
      change ((starRingEnd ℂ) ⟪u,v⟫_ℂ*⟪u,v⟫_ℂ).re = _
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    change 1^2-2*(⟪v,u⟫_ℂ*⟪u,v⟫_ℂ).re+‖⟪v,u⟫_ℂ‖^2 = _
    rw [hc,norm_inner_symm v u]
    ring
  have hb := act_norm_le (ray u-ray v) u
  rw [hu,mul_one,he] at hb
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [hs] at hsq
  exact hsq

/-- Two nearly orthogonal unit rays cannot both receive the same nearby
basis ray when `(2 t)²+s²<1`. -/
theorem no_common_near_ray (u v : QutritVector) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (E : QutritMatrix) (t s : ℝ) (_ht : 0 ≤ t) (_hs : 0 ≤ s)
    (hsmall : (2*t)^2+s^2 < 1) (hoverlap : ‖⟪u,v⟫_ℂ‖ ≤ s)
    (huE : ‖ray u-E‖ ≤ t) (hvE : ‖ray v-E‖ ≤ t) : False := by
  have hd : ‖ray u-ray v‖ ≤ 2*t := by
    have h := norm_add_le (ray u-E) (E-ray v)
    rw [sub_add_sub_cancel,norm_sub_rev E (ray v)] at h
    linarith
  have hdist := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have ho := pow_le_pow_left₀ (norm_nonneg _) hoverlap 2
  have htrans := transverse_le_ray_distance u v hu hv
  nlinarith

end
end AME113Results.QutritRaySeparation
