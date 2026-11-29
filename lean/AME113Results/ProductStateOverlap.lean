import AME113Results.ProductBases
import AME113Results.ProductRank

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators InnerProductSpace Matrix

private theorem productBasis_at_zero (v : Fin 3 → ℂ) (hv : ∑ s, ‖v s‖^2 = 1) :
    ∃ B : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)), B 0 = WithLp.toLp 2 v := by
  classical
  let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 v
  have hnorm : ‖w‖=1 := by
    have he : ‖w‖^2 = 1 := (EuclideanSpace.norm_sq_eq w).trans hv
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he)
  let S : Set (Fin 3) := {0}
  let f := fun _ : Fin 3 => w
  have ho : Orthonormal ℂ (S.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro a b
    have h : a = b := Subtype.ext
      ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)
    rw [if_pos h]
    change ⟪w,w⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  obtain ⟨B, hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, hB 0 (by simp [S])⟩

/-- Every unit product vector has squared overlap at most 1/729 with
an eleven-qutrit AME state. -/
theorem ame_productState_overlap_le {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (v : LocalFactors 11 3) (hv : UnitLocalFactors v) :
    ‖⟪productState v, ψ⟫_ℂ‖^2 ≤ 1/729 := by
  classical
  choose B hB using fun i => productBasis_at_zero (v i) (hv i)
  let U (i : Fin 11) : QutritMatrix := fun a s => star ((B i a).ofLp s)
  have hU (i : Fin 11) : IsQutritUnitary (U i) := by
    have hh : U i * (U i)ᴴ = 1 := by
      apply Matrix.ext
      intro a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h := (orthonormal_iff_ite.mp (B i).orthonormal) a b
      rw [PiLp.inner_apply] at h
      change (∑ s : Fin 3, star ((B i a).ofLp s) * star (star ((B i b).ofLp s))) = _
      simpa only [RCLike.inner_apply', ← Complex.star_def, star_star] using h
    exact ⟨hh, mul_eq_one_comm.mp hh⟩
  have he : productBasisTransform U ψ (0 : Config 11 3) = ⟪productState v, ψ⟫_ℂ := by
    rw [PiLp.inner_apply]
    change (∑ x : Config 11 3, (∏ i, star ((B i 0).ofLp (x i))) * ψ x) =
      ∑ x : Config 11 3, ⟪∏ i, v i (x i), ψ x⟫_ℂ
    simp only [hB, WithLp.ofLp_toLp, RCLike.inner_apply', map_prod, ← Complex.star_def]
  rw [← he]
  exact AME113.normSq_le (isAME_productBasisTransform hψ U hU) 0

end AME113Results
