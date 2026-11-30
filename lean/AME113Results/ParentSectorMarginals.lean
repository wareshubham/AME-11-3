import AME113Results.ParentSectorAlgebra
import AME113Results.ParentMarginalCoordinates
import AME113Results.FiveSitePurity

/-!
# Physical sector projections on every five-site cut

The same ground vector is represented on every cut by a Hermitian idempotent.
Its marginal is calculated directly from its amplitudes and the AME equations.
-/

namespace AME113Results.ParentSectorMarginals

open OpenQuantumProblem35 Finset ParentHamiltonianPhysical ParentGroundAlgebra
  ParentSectorAlgebra ParentMarginalCoordinates FiveSitePurity
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

theorem fiveRepresentative_zero (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    fiveRepresentative ψ π 0 = 0 := by
  ext a b
  simp [fiveRepresentative]

theorem fiveRepresentative_add (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (u v : Config 11 3 → ℂ) :
    fiveRepresentative ψ π (u + v) =
      fiveRepresentative ψ π u + fiveRepresentative ψ π v := by
  ext a b
  simp [fiveRepresentative, add_mul, sum_add_distrib, mul_add]

/-- A fixed physical sector, represented on another five-site cut. -/
def sectorOnCut {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) (E : SixSet) : Matrix (Config 5 3) (Config 5 3) ℂ :=
  fiveRepresentative ψ (cutPermutation E) (sectorVector hψ D j).val

theorem sectorOnCut_action {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    fiveAction ψ (cutPermutation E) (sectorOnCut hψ D j E) =
      (sectorVector hψ D j).val :=
  ground_fiveRepresentative hψ _ E

theorem sectorOnCut_self {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    sectorOnCut hψ D j D = sectorMatrix hψ D j :=
  fiveRepresentative_fiveAction hψ _ _

theorem cutProduct_sector {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    cutProduct D (sectorVector hψ D j) (sectorVector hψ D j) =
      (sectorVector hψ D j).val := by
  unfold cutProduct
  change fiveAction ψ (cutPermutation D)
    (sectorOnCut hψ D j D * sectorOnCut hψ D j D) = _
  rw [sectorOnCut_self, (sectorMatrix_isStarProjection hψ D j).isIdempotentElem]
  rfl

theorem cutAdjoint_sector {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    cutAdjoint D (sectorVector hψ D j) = (sectorVector hψ D j).val := by
  unfold cutAdjoint
  change fiveAction ψ (cutPermutation D) (sectorOnCut hψ D j D)ᴴ = _
  rw [sectorOnCut_self, sectorMatrix_hermitian]
  rfl

theorem sectorOnCut_idempotent {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    sectorOnCut hψ D j E * sectorOnCut hψ D j E = sectorOnCut hψ D j E := by
  have h := fiveRepresentative_cutProduct hψ D E
    (sectorVector hψ D j) (sectorVector hψ D j)
  rw [cutProduct_sector] at h
  exact h.symm

theorem sectorOnCut_hermitian {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    (sectorOnCut hψ D j E)ᴴ = sectorOnCut hψ D j E := by
  have h := fiveRepresentative_cutAdjoint hψ D E (sectorVector hψ D j)
  rw [cutAdjoint_sector] at h
  exact h.symm

theorem sectorOnCut_projection {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) : IsStarProjection (sectorOnCut hψ D j E) :=
  ⟨sectorOnCut_idempotent hψ D E j, sectorOnCut_hermitian hψ D E j⟩

theorem sectorOnCut_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    Matrix.trace (sectorOnCut hψ D j E) = (sectorRank hψ D j : ℂ) := by
  have h := fiveAction_inner hψ (cutPermutation E)
    (sectorOnCut hψ D j E) (sectorOnCut hψ D j E)
  rw [sectorOnCut_action, sectorOnCut_hermitian, sectorOnCut_idempotent,
    sectorVector_norm_sq] at h
  linear_combination -(243 : ℂ) * h

theorem sectorOnCut_rank {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    Matrix.rank (sectorOnCut hψ D j E) = sectorRank hψ D j := by
  have h := sectorOnCut_trace hψ D E j
  rw [projector_trace_eq_rank _ (sectorOnCut_idempotent hψ D E j)] at h
  exact_mod_cast h

theorem fiveMarginal_fiveAction {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (A : Matrix (Config 5 3) (Config 5 3) ℂ) :
    fiveMarginal (mkStateVector (fiveAction ψ π A)) π = (1 / 243 : ℂ) • (A * Aᴴ) := by
  classical
  ext a b
  simp only [fiveMarginal, fiveAction_split, star_sum,
    star_mul, sum_mul, mul_sum]
  calc
    _ = ∑ c : Config 5 3, ∑ d : Config 5 3,
        A a d * star (A b c) * ∑ z : Config 6 3,
          ψ (AME113.splitEquiv π (d,z)) * star (ψ (AME113.splitEquiv π (c,z))) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _ = _ := by
      simp_rw [AME113.ame_entry hψ π]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        mul_sum, smul_eq_mul]
      ring

theorem sectorVector_fiveMarginal {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    fiveMarginal (mkStateVector (sectorVector hψ D j).val) (cutPermutation E) =
      (1 / 243 : ℂ) • sectorOnCut hψ D j E := by
  rw [← sectorOnCut_action hψ D E j, fiveMarginal_fiveAction hψ,
    sectorOnCut_hermitian, sectorOnCut_idempotent]

theorem fiveMarginal_smul (v : StateVector 11 3) (π : Equiv.Perm (Fin 11)) (c : ℂ) :
    fiveMarginal (c • v) π = (c * star c) • fiveMarginal v π := by
  ext a b
  simp only [fiveMarginal, PiLp.smul_apply, smul_eq_mul, star_mul,
    Matrix.smul_apply, mul_sum]
  apply sum_congr rfl
  intro z _
  ring

def sectorScale {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) (j : Sector hψ D) : ℝ :=
  Real.sqrt (243 / (sectorRank hψ D j : ℝ))

/-- A normalized vector in a physical ground sector. -/
def normalizedSector {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) : StateVector 11 3 :=
  (sectorScale hψ D j : ℂ) • mkStateVector (sectorVector hψ D j).val

theorem sectorScale_sq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    sectorScale hψ D j ^ 2 = 243 / (sectorRank hψ D j : ℝ) := by
  apply Real.sq_sqrt
  positivity

theorem sectorVector_norm {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    ‖mkStateVector (sectorVector hψ D j).val‖ ^ 2 = (sectorRank hψ D j : ℝ) / 243 := by
  have h := sectorVector_norm_sq hψ D j
  rw [dotProduct_comm] at h
  rw [← EuclideanSpace.inner_eq_star_dotProduct
    (mkStateVector (sectorVector hψ D j).val) (mkStateVector (sectorVector hψ D j).val),
    inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖mkStateVector (sectorVector hψ D j).val‖)^2 =
    (sectorRank hψ D j : ℂ) / 243 at h
  rw [← Complex.ofReal_pow] at h
  simpa only [Complex.ofReal_re, Complex.div_ofNat_re, Complex.natCast_re]
    using congrArg Complex.re h

theorem normalizedSector_normalized {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) : IsNormalized (normalizedSector hψ D j) := by
  have hr : (sectorRank hψ D j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (sectorRank_pos hψ D j))
  have hn : ‖normalizedSector hψ D j‖ ^ 2 = 1 := by
    rw [normalizedSector, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, sectorScale_sq, sectorVector_norm]
    field_simp
  unfold IsNormalized
  nlinarith [norm_nonneg (normalizedSector hψ D j)]

theorem normalizedSector_fiveMarginal {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    fiveMarginal (normalizedSector hψ D j) (cutPermutation E) =
      (1 / (sectorRank hψ D j : ℂ)) • sectorOnCut hψ D j E := by
  rw [normalizedSector, fiveMarginal_smul, sectorVector_fiveMarginal, smul_smul]
  congr 1
  have hs : (sectorScale hψ D j : ℂ) ^ 2 = 243 / (sectorRank hψ D j : ℂ) := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat] using congrArg Complex.ofReal (sectorScale_sq hψ D j)
  rw [show star (sectorScale hψ D j : ℂ) = (sectorScale hψ D j : ℂ) from
    Complex.conj_ofReal _, ← pow_two, hs]
  ring

theorem normalizedSector_fivePurity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    Matrix.trace (fiveMarginal (normalizedSector hψ D j) (cutPermutation E) *
      fiveMarginal (normalizedSector hψ D j) (cutPermutation E)) =
      1 / (sectorRank hψ D j : ℂ) := by
  have hr : (sectorRank hψ D j : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (sectorRank_pos hψ D j))
  rw [normalizedSector_fiveMarginal, Matrix.smul_mul, Matrix.mul_smul,
    sectorOnCut_idempotent, Matrix.trace_smul, Matrix.trace_smul, sectorOnCut_trace]
  simp only [smul_eq_mul]
  field_simp

theorem cutProduct_distinct_sectors {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) {i j : Sector hψ D} (hij : i ≠ j) :
    cutProduct D (sectorVector hψ D i) (sectorVector hψ D j) = 0 := by
  unfold cutProduct
  change fiveAction ψ (cutPermutation D)
    (sectorOnCut hψ D i D * sectorOnCut hψ D j D) = 0
  rw [sectorOnCut_self, sectorOnCut_self, sectorMatrix_orthogonal hψ D hij,
    fiveAction_zero]

theorem sectorOnCut_orthogonal {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) {i j : Sector hψ D} (hij : i ≠ j) :
    sectorOnCut hψ D i E * sectorOnCut hψ D j E = 0 := by
  have h := fiveRepresentative_cutProduct hψ D E
    (sectorVector hψ D i) (sectorVector hψ D j)
  rw [cutProduct_distinct_sectors hψ D hij, fiveRepresentative_zero] at h
  exact h.symm

theorem fiveAction_sum {ι : Type*} [Fintype ι] (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) (A : ι → Matrix (Config 5 3) (Config 5 3) ℂ) :
    fiveAction ψ π (∑ i, A i) = ∑ i, fiveAction ψ π (A i) := by
  funext x
  simp only [fiveAction, Matrix.sum_apply, sum_mul, Finset.sum_apply]
  exact sum_comm

theorem sum_sectorVector {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    ∑ j : Sector hψ D, (sectorVector hψ D j).val = (fun x => ψ x) := by
  change ∑ j, fiveAction ψ (cutPermutation D) (sectorMatrix hψ D j) = _
  rw [← fiveAction_sum, sum_sectorMatrix, fiveAction_one]

theorem normalizedSector_orthonormal {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) : Orthonormal ℂ (normalizedSector hψ D) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, normalizedSector_normalized hψ D i]
    norm_num
  · rw [if_neg hij]
    unfold normalizedSector
    rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, sectorVector_orthogonal hψ D hij]
    simp

end

end AME113Results.ParentSectorMarginals
