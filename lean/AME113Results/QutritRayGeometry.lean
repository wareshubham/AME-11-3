import AME113Results.QutritRayDistance

/-! Coordinate-free vector and rank-one geometry for quantitative qutrit rounding. -/

namespace AME113Results.QutritRayGeometry

open QutritTopRay QutritRayDistance Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

def act (A : QutritMatrix) (u : QutritVector) : QutritVector :=
  WithLp.toLp 2 (A *ᵥ u)

def basisVector (j : Fin 3) : QutritVector := PiLp.single 2 j 1

@[simp] theorem basisVector_norm (j : Fin 3) : ‖basisVector j‖ = 1 := by
  simp [basisVector,PiLp.norm_single]

@[simp] theorem inner_basisVector (j : Fin 3) (u : QutritVector) :
    ⟪basisVector j,u⟫_ℂ = u j := by
  simp [basisVector,PiLp.inner_apply]

@[simp] theorem act_basisVector (A : QutritMatrix) (j : Fin 3) (i : Fin 3) :
    act A (basisVector j) i = A i j := by
  simp [act,basisVector]

theorem act_mul (A B : QutritMatrix) (u : QutritVector) :
    act A (act B u) = act (A*B) u := by
  unfold act
  rw [← Matrix.mulVec_mulVec]

@[simp] theorem act_one (u : QutritVector) : act 1 u = u := by
  apply PiLp.ext
  exact congrFun (Matrix.one_mulVec (u : Fin 3 → ℂ))

theorem act_sub (A : QutritMatrix) (u v : QutritVector) :
    act A (u-v) = act A u-act A v := by
  apply PiLp.ext
  exact congrFun (Matrix.mulVec_sub A (u : Fin 3 → ℂ) v)

theorem act_sub_matrix (A B : QutritMatrix) (u : QutritVector) :
    act (A-B) u = act A u-act B u := by
  apply PiLp.ext
  exact congrFun (Matrix.sub_mulVec A B (u : Fin 3 → ℂ))

theorem act_inner_adjoint (A : QutritMatrix) (u v : QutritVector) :
    ⟪act A u,v⟫_ℂ = ⟪u,act Aᴴ v⟫_ℂ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',act,Matrix.mulVec,
    dotProduct,map_sum,map_mul,mul_sum,sum_mul,Matrix.conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (star (A j i)*star (u i))*v j = star (u i)*(star (A j i)*v j)
  ring

theorem act_inner_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ) (u v : QutritVector) :
    ⟪act (U : QutritMatrix) u,act (U : QutritMatrix) v⟫_ℂ = ⟪u,v⟫_ℂ := by
  have hU : (U : QutritMatrix)ᴴ*(U : QutritMatrix) = 1 := Unitary.coe_star_mul_self U
  rw [act_inner_adjoint,act_mul,hU,act_one]

theorem act_norm_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ) (u : QutritVector) :
    ‖act (U : QutritMatrix) u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),act_inner_unitary,← norm_sq_eq_re_inner]

theorem act_norm_le (A : QutritMatrix) (u : QutritVector) :
    ‖act A u‖ ≤ ‖A‖*‖u‖ := A.l2_opNorm_mulVec u

theorem entry_norm_le (A : QutritMatrix) (i j : Fin 3) : ‖A i j‖ ≤ ‖A‖ := by
  have h := (PiLp.norm_apply_le (act A (basisVector j)) i).trans (act_norm_le A (basisVector j))
  simpa using h

theorem ray_act (A : QutritMatrix) (u : QutritVector) :
    ray (act A u) = A*ray u*Aᴴ := by
  change Matrix.vecMulVec (A *ᵥ u) (star (A *ᵥ u)) =
    A*Matrix.vecMulVec (u : Fin 3 → ℂ) (star (u : Fin 3 → ℂ))*Aᴴ
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]

@[simp] theorem ray_basisVector (j : Fin 3) : ray (basisVector j) = coordinateRay j := by
  ext a b
  by_cases ha : a = j <;> by_cases hb : b = j <;>
    simp [ray,basisVector,PiLp.single_apply,coordinateRay,Matrix.diagonal,ha,hb]
  all_goals aesop

theorem ray_distance_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ) (u v : QutritVector) :
    ‖ray (act (U : QutritMatrix) u)-ray (act (U : QutritMatrix) v)‖ =
      ‖ray u-ray v‖ := by
  rw [ray_act,ray_act,← Matrix.sub_mul,← Matrix.mul_sub,norm_unitary_conjugate]

theorem ray_overlap (u v : QutritVector) :
    Matrix.trace (ray u*ray v) = (‖⟪u,v⟫_ℂ‖^2 : ℝ) := by
  change Matrix.trace (Matrix.vecMulVec (u : Fin 3 → ℂ) (star (u : Fin 3 → ℂ))*
    Matrix.vecMulVec (v : Fin 3 → ℂ) (star (v : Fin 3 → ℂ))) = _
  rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_smul]
  have hi : star (u : Fin 3 → ℂ) ⬝ᵥ (v : Fin 3 → ℂ) = ⟪u,v⟫_ℂ := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  have hc : (u : Fin 3 → ℂ) ⬝ᵥ star (v : Fin 3 → ℂ) = star ⟪u,v⟫_ℂ := by
    simp [PiLp.inner_apply,dotProduct,star_sum,star_mul]
  rw [hi,hc]
  change ⟪u,v⟫_ℂ*(starRingEnd ℂ) ⟪u,v⟫_ℂ = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem ray_difference_det_general (u v : QutritVector) :
    Matrix.det (ray u-ray v) = 0 := by
  simp [Matrix.det_fin_three,ray]
  ring

theorem ray_difference_trace_square_general (u v : QutritVector)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (Matrix.trace ((ray u-ray v)*(ray u-ray v))).re = 2*(1-‖⟪u,v⟫_ℂ‖^2) := by
  have he : (ray u-ray v)*(ray u-ray v) =
      ray u*ray u-ray u*ray v-ray v*ray u+ray v*ray v := by noncomm_ring
  rw [he,ray_idempotent u hu,ray_idempotent v hv,Matrix.trace_add,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_mul_comm (ray v),
    ray_overlap,trace_ray,trace_ray,hu,hv]
  norm_num [← Complex.ofReal_pow]
  ring

/-- Projector distance loses no factor when compared with unit-vector distance. -/
theorem ray_distance_le_vector_distance (u v : QutritVector)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖ray u-ray v‖ ≤ ‖u-v‖ := by
  apply norm_le_of_traceless_det_zero (ray u-ray v)
    ((show (ray u).IsHermitian from ray_hermitian u).sub (ray_hermitian v))
  · rw [Matrix.trace_sub,trace_ray,trace_ray,hu,hv]
    norm_num
  · exact ray_difference_det_general u v
  · exact norm_nonneg _
  · rw [ray_difference_trace_square_general u v hu hv,norm_sub_sq (𝕜 := ℂ),hu,hv]
    have h := sq_nonneg (1-(⟪u,v⟫_ℂ).re)
    have hi := sq_nonneg (⟪u,v⟫_ℂ).im
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change 2*(1-((⟪u,v⟫_ℂ).re*(⟪u,v⟫_ℂ).re+
      (⟪u,v⟫_ℂ).im*(⟪u,v⟫_ℂ).im)) ≤
      2*(1^2-2*(⟪u,v⟫_ℂ).re+1^2)
    nlinarith

end
end AME113Results.QutritRayGeometry
