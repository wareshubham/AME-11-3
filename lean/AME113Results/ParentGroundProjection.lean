import AME113Results.ParentSectorMarginals
import AME113Results.WeylSpectrum
import AME113Results.WeylDephasing

/-! The actual ground-space orthogonal projection from the physical sectors. -/

namespace AME113Results.ParentGroundProjection

open OpenQuantumProblem35 Finset ParentSectorAlgebra ParentSectorMarginals
  ParentHamiltonianPhysical
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 50000

variable {n : ℕ} {κ : Type*} [Fintype κ]

def frameProjection (a : κ → StateVector n 3) : Matrix (Config n 3) (Config n 3) ℂ :=
  ∑ j, density (a j)

theorem matrixAct_density (a v : StateVector n 3) :
    matrixAct (density a) v = ⟪a,v⟫_ℂ • a := by
  apply PiLp.ext
  intro x
  change (Matrix.vecMulVec (a : Config n 3 → ℂ) (star (a : Config n 3 → ℂ)) *ᵥ
    (v : Config n 3 → ℂ)) x = _
  rw [Matrix.vecMulVec_mulVec, star_dotProduct_eq_state_inner]
  exact mul_comm _ _

theorem matrixAct_matrix_sum (A : κ → Matrix (Config n 3) (Config n 3) ℂ)
    (v : StateVector n 3) : matrixAct (∑ j, A j) v = ∑ j, matrixAct (A j) v := by
  apply PiLp.ext
  intro x
  simp only [matrixAct, Matrix.sum_mulVec, WithLp.ofLp_toLp, Finset.sum_apply,
    WithLp.ofLp_sum]

theorem frameProjection_action (a : κ → StateVector n 3) (v : StateVector n 3) :
    matrixAct (frameProjection a) v = ∑ j, ⟪a j,v⟫_ℂ • a j := by
  rw [frameProjection, matrixAct_matrix_sum]
  simp only [matrixAct_density]

theorem frameProjection_hermitian (a : κ → StateVector n 3) :
    (frameProjection a)ᴴ = frameProjection a := by
  simp only [frameProjection, Matrix.conjTranspose_sum, density_adjoint]

theorem frameProjection_fix (a : κ → StateVector n 3) (ha : Orthonormal ℂ a) (j : κ) :
    matrixAct (frameProjection a) (a j) = a j := by
  classical
  rw [frameProjection_action]
  simp only [orthonormal_iff_ite.mp ha]
  simp

theorem frameProjection_idempotent (a : κ → StateVector n 3) (ha : Orthonormal ℂ a) :
    frameProjection a * frameProjection a = frameProjection a := by
  have hfix (j : κ) : frameProjection a * density (a j) = density (a j) := by
    rw [density, Matrix.mul_vecMulVec]
    exact congrArg (fun v : StateVector n 3 => Matrix.vecMulVec
      (v : Config n 3 → ℂ) (star (a j : Config n 3 → ℂ))) (frameProjection_fix a ha j)
  calc
    _ = frameProjection a * ∑ j, density (a j) := rfl
    _ = ∑ j, frameProjection a * density (a j) := by rw [mul_sum]
    _ = ∑ j, density (a j) := sum_congr rfl (fun j _ => hfix j)
    _ = _ := rfl

theorem frameProjection_isStarProjection (a : κ → StateVector n 3) (ha : Orthonormal ℂ a) :
    IsStarProjection (frameProjection a) :=
  ⟨frameProjection_idempotent a ha, frameProjection_hermitian a⟩

theorem frameProjection_norm_sq (a : κ → StateVector n 3) (ha : Orthonormal ℂ a)
    (v : StateVector n 3) :
    ‖matrixAct (frameProjection a) v‖^2 = ∑ j, ‖⟪a j,v⟫_ℂ‖^2 := by
  rw [frameProjection_action, norm_sq_eq_re_inner (𝕜 := ℂ), ha.inner_sum]
  change (∑ j, star ⟪a j,v⟫_ℂ * ⟪a j,v⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm, AME113.mul_star_self_eq, Complex.ofReal_re]

theorem frameProjection_perp_norm_sq (a : κ → StateVector n 3) (ha : Orthonormal ℂ a)
    (v : StateVector n 3) :
    ‖v-matrixAct (frameProjection a) v‖^2 =
      ‖v‖^2 - ∑ j, ‖⟪a j,v⟫_ℂ‖^2 := by
  have hnorm := frameProjection_norm_sq a ha v
  have horth : ⟪matrixAct (frameProjection a) v,v⟫_ℂ =
      ⟪matrixAct (frameProjection a) v,matrixAct (frameProjection a) v⟫_ℂ := by
    rw [matrixAct_inner_adjoint, frameProjection_hermitian]
    rw [matrixAct_inner_adjoint, frameProjection_hermitian, matrixAct_mul,
      frameProjection_idempotent a ha]
  rw [norm_sub_sq (𝕜 := ℂ)]
  have hr := congrArg Complex.re horth
  rw [inner_self_eq_norm_sq_to_K] at hr
  change (inner (𝕜 := ℂ) (matrixAct (frameProjection a) v) v).re =
    ((Complex.ofReal ‖matrixAct (frameProjection a) v‖)^2).re at hr
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hr
  rw [← inner_conj_symm] at hr
  simp only [Complex.conj_re] at hr
  change ‖v‖^2 - 2*(⟪v,matrixAct (frameProjection a) v⟫_ℂ).re +
    ‖matrixAct (frameProjection a) v‖^2 = _
  linarith

def groundProjection {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    Matrix (Config 11 3) (Config 11 3) ℂ := frameProjection (normalizedSector hψ D)

theorem groundProjection_isStarProjection {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) : IsStarProjection (groundProjection hψ D) :=
  frameProjection_isStarProjection _ (normalizedSector_orthonormal hψ D)

theorem normalizedSector_mem_groundSpace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    (fun x => normalizedSector hψ D j x) ∈ groundSpace ψ :=
  (groundSpace ψ).smul_mem (sectorScale hψ D j : ℂ) (sectorVector hψ D j).property

theorem matrix_sector_expansion {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (A : groundMatrixAlgebra hψ D) :
    A.val = ∑ j : Sector hψ D, j A • sectorMatrix hψ D j := by
  have h := congrArg (groundMatrixAlgebra hψ D).subtype
    (ParentFiniteSectors.sector_expansion (groundMatrixAlgebra hψ D) A)
  simpa only [map_sum, map_smul, StarSubalgebra.coe_subtype, sectorMatrix] using h

theorem fiveAction_sector_expansion {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (A : groundMatrixAlgebra hψ D) :
    fiveAction ψ (cutPermutation D) A.val =
      ∑ j : Sector hψ D, j A • (sectorVector hψ D j).val := by
  have h := congrArg (fiveAction ψ (cutPermutation D)) (matrix_sector_expansion hψ D A)
  simpa only [fiveAction_sum, fiveAction_smul, sectorVector] using h

theorem mem_algebra_of_fiveAction_eq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (A : Matrix (Config 5 3) (Config 5 3) ℂ) (v : groundSpace ψ)
    (hA : fiveAction ψ (cutPermutation D) A = v.val) : A ∈ groundMatrixAlgebra hψ D := by
  change fiveAction ψ (cutPermutation D) A ∈ groundSpace ψ
  exact hA.symm ▸ v.property

def groundRepresentativeElement {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (v : groundSpace ψ) : groundMatrixAlgebra hψ D :=
  ⟨fiveRepresentative ψ (cutPermutation D) v.val,
    mem_algebra_of_fiveAction_eq hψ D _ v (ground_fiveRepresentative hψ v D)⟩

theorem groundRepresentativeElement_action {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (v : groundSpace ψ) :
    fiveAction ψ (cutPermutation D) (groundRepresentativeElement hψ D v).val = v.val :=
  ground_fiveRepresentative hψ v D

theorem ground_vector_sector_expansion {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (v : groundSpace ψ) :
    ∃ c : Sector hψ D → ℂ, v.val = ∑ j, c j • (sectorVector hψ D j).val := by
  let A := groundRepresentativeElement hψ D v
  refine ⟨fun j => j A, ?_⟩
  exact (groundRepresentativeElement_action hψ D v).symm.trans
    (fiveAction_sector_expansion hψ D A)

theorem groundProjection_mem_groundSpace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (v : Config 11 3 → ℂ) : groundProjection hψ D *ᵥ v ∈ groundSpace ψ := by
  have h := congrArg (fun w : StateVector 11 3 => (w : Config 11 3 → ℂ))
    (frameProjection_action (normalizedSector hψ D) (mkStateVector v))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at h
  change groundProjection hψ D *ᵥ v = _ at h
  rw [h]
  change (∑ j, ⟪normalizedSector hψ D j,mkStateVector v⟫_ℂ •
    (fun x => normalizedSector hψ D j x)) ∈ groundSpace ψ
  exact (groundSpace ψ).sum_mem (fun j _ => (groundSpace ψ).smul_mem _
    (normalizedSector_mem_groundSpace hψ D j))

theorem groundProjection_fix_sectorVector {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    groundProjection hψ D *ᵥ (sectorVector hψ D j).val = (sectorVector hψ D j).val := by
  have hs : (sectorScale hψ D j : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hsq := sectorScale_sq hψ D j
    have hr : (0 : ℝ) < sectorRank hψ D j := by exact_mod_cast sectorRank_pos hψ D j
    have hp : (0 : ℝ) < 243/(sectorRank hψ D j : ℝ) := by positivity
    intro hz
    rw [hz] at hsq
    nlinarith
  have h := congrArg (fun w : StateVector 11 3 => (w : Config 11 3 → ℂ))
    (frameProjection_fix (normalizedSector hψ D) (normalizedSector_orthonormal hψ D) j)
  change groundProjection hψ D *ᵥ ((sectorScale hψ D j : ℂ) • (sectorVector hψ D j).val) =
    (sectorScale hψ D j : ℂ) • (sectorVector hψ D j).val at h
  rw [Matrix.mulVec_smul] at h
  funext x
  exact mul_left_cancel₀ hs (congrFun h x)

theorem groundProjection_fix_iff {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (v : Config 11 3 → ℂ) :
    groundProjection hψ D *ᵥ v = v ↔ v ∈ groundSpace ψ := by
  constructor
  · intro h
    rw [← h]
    exact groundProjection_mem_groundSpace hψ D v
  · intro hv
    obtain ⟨c,hc⟩ := ground_vector_sector_expansion hψ D ⟨v,hv⟩
    change v = _ at hc
    rw [hc, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, groundProjection_fix_sectorVector]

theorem groundProjection_kernel_iff {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (v : Config 11 3 → ℂ) :
    groundProjection hψ D *ᵥ v = v ↔ parentHamiltonian ψ *ᵥ v = 0 :=
  groundProjection_fix_iff hψ D v

end

end AME113Results.ParentGroundProjection
