import AME113Results.ParentClassicalMisses
import AME113Results.ParentOneSiteSpectrum
import AME113Results.ParentSectorPurities

/-! An actual product-eigenbasis Born law and its five-site all-hit bounds. -/

namespace AME113Results.ParentBornMeasurement

open OpenQuantumProblem35 Finset AS ParentClassicalMisses ParentOneSiteSpectrum
  ParentSectorAlgebra ParentSectorMarginals ParentSectorPurities ParentHamiltonianPhysical
  ParentMarginalCoordinates FiveSitePurity
open scoped BigOperators Matrix ComplexOrder

noncomputable section

def bornWeight (ψ : StateVector 11 3) (x : Config 11 3) : ℝ := ‖ψ x‖^2

def measurementMiss (t : Config 11 3) (x : Config 11 3) : Finset (Fin 11) :=
  univ.filter (fun i => x i ≠ t i)

theorem bornWeight_nonneg (ψ : StateVector 11 3) (x : Config 11 3) :
    0 ≤ bornWeight ψ x := sq_nonneg _

theorem bornWeight_sum (ψ : StateVector 11 3) (hψ : IsNormalized ψ) :
    ∑ x, bornWeight ψ x = 1 := by
  change (∑ x, ‖ψ x‖^2) = 1
  rw [← EuclideanSpace.norm_sq_eq, hψ]
  norm_num

theorem disjoint_measurementMiss (S : Finset (Fin 11)) (t x : Config 11 3) :
    Disjoint S (measurementMiss t x) ↔ ∀ i ∈ S, x i = t i := by
  simp only [measurementMiss, disjoint_left, mem_filter, mem_univ, true_and]
  constructor
  · intro h i hi
    by_contra hn
    exact h hi hn
  · intro h i hi hn
    exact hn (h i hi)

theorem hitProbability_eq_reduced (ψ : StateVector 11 3) (t : Config 11 3)
    (S : Finset (Fin 11)) :
    hitProbability (bornWeight ψ) (measurementMiss t) S =
      (reduced S ψ (fun i => t i) (fun i => t i)).re := by
  have h := pinnedEntry_eq_reduced S ψ t t
  have he (x : Config 11 3) (hx : ∀ i ∈ S, x i = t i) :
      (fun i => if i ∈ S then t i else x i) = x := by
    funext i
    by_cases hi : i ∈ S
    · simpa only [if_pos hi] using (hx i hi).symm
    · simp only [if_neg hi]
  calc
    _ = (pinnedEntry S ψ t t).re := by
      unfold hitProbability pinnedEntry
      rw [Complex.re_sum]
      apply sum_congr rfl
      intro x _
      simp only [disjoint_measurementMiss]
      by_cases hx : ∀ i ∈ S, x i = t i
      · rw [if_pos hx, if_pos hx, he x hx, AME113.mul_star_self_eq, Complex.ofReal_re]
        rfl
      · simp only [if_neg hx, Complex.zero_re]
    _ = _ := congrArg Complex.re h

theorem missProbability_eq_one_sub_hit (ψ : StateVector 11 3) (hψ : IsNormalized ψ)
    (t : Config 11 3) (i : Fin 11) :
    missProbability (bornWeight ψ) (measurementMiss t) i =
      1-hitProbability (bornWeight ψ) (measurementMiss t) {i} := by
  rw [← bornWeight_sum ψ hψ]
  unfold missProbability hitProbability
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [disjoint_singleton_left]
  by_cases hx : i ∈ measurementMiss t x <;> simp [hx]

theorem eigenbasis_missProbability (ψ : StateVector 11 3) (hψ : IsNormalized ψ)
    (i : Fin 11) :
    missProbability (bornWeight (eigenbasisState ψ)) (measurementMiss (hitValue ψ)) i =
      oneMissRate ψ i := by
  rw [missProbability_eq_one_sub_hit _ (eigenbasisState_normalized ψ hψ),
    hitProbability_eq_reduced]
  have he : (fun j : ({i} : Finset (Fin 11)) => hitValue ψ j) =
      oneConfigEquiv i (hitValue ψ i) := by
    funext j
    have hj : j.val = i := mem_singleton.mp j.property
    simp only [oneConfigEquiv, Equiv.coe_fn_mk, hj]
  rw [he]
  change 1-(oneMarginal (eigenbasisState ψ) i (hitValue ψ i) (hitValue ψ i)).re = _
  rw [eigenbasisState_oneMarginal, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitary_conjugate_projection {P A : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hA : Aᴴ*A = 1) : IsStarProjection (A*P*Aᴴ) := by
  constructor
  · change (A*P*Aᴴ)*(A*P*Aᴴ) = A*P*Aᴴ
    calc
      _ = A*P*(Aᴴ*A)*P*Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.mul_one]; rw [Matrix.mul_assoc A P P, hP.isIdempotentElem]
  · change (A*P*Aᴴ)ᴴ = A*P*Aᴴ
    have hp : Pᴴ = P := hP.isSelfAdjoint
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hp]
    simp only [Matrix.mul_assoc]

theorem projection_diag_le_one {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (a : ι) :
    (P a a).re ≤ 1 := by
  have h := (ParentSwapPositivity.projection_posSemidef hP.one_sub).diag_nonneg (i := a)
  have hr := (Complex.nonneg_iff.mp h).1
  simpa only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
    sub_nonneg] using hr

theorem rotatedSector_five_diagonal_bound {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) (U : Fin 11 → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) (a : Config 5 3) :
    (fiveMarginal (productBasisTransform U (normalizedSector hψ D j))
      (cutPermutation E) a a).re ≤ 1/(sectorRank hψ D j : ℝ) := by
  let A := productMatrix (localRowMatrices (cutPermutation E) U)
  let P := sectorOnCut hψ D j E
  have hA : Aᴴ*A = 1 := productMatrix_col_unitary _ (fun i => hU _)
  have hp : IsStarProjection P := sectorOnCut_projection hψ D E j
  have hdiag := projection_diag_le_one (unitary_conjugate_projection hp hA) a
  have hr : (0 : ℝ) ≤ 1/(sectorRank hψ D j : ℝ) := by positivity
  rw [fiveMarginal_local_unitary U hU, normalizedSector_fiveMarginal,
    Matrix.mul_smul, Matrix.smul_mul]
  change (((1/(sectorRank hψ D j : ℂ)) • (A*P*Aᴴ)) a a).re ≤ _
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hc : (1/(sectorRank hψ D j : ℂ)) = Complex.ofReal (1/(sectorRank hψ D j : ℝ)) := by
    push_cast
    rfl
  rw [hc, Complex.re_ofReal_mul]
  exact (mul_le_mul_of_nonneg_left hdiag hr).trans_eq (mul_one _)

theorem sector_five_hit_bound {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (hr : 7 ≤ sectorRank hψ D j)
    (S : Finset (Fin 11)) (hS : S.card = 5) :
    hitProbability (bornWeight (eigenbasisState (normalizedSector hψ D j)))
      (measurementMiss (hitValue (normalizedSector hψ D j))) S ≤ (1/7 : ℝ) := by
  let E : SixSet := ⟨Sᶜ, by simp [card_compl, hS]⟩
  have hE : E.valᶜ = S := by simp only [E, compl_compl]
  rw [hitProbability_eq_reduced]
  let a : ConfigOn S 3 := fun i => hitValue (normalizedSector hψ D j) i
  have hbound : (reduced E.valᶜ (eigenbasisState (normalizedSector hψ D j))
      (fun i => hitValue (normalizedSector hψ D j) i)
      (fun i => hitValue (normalizedSector hψ D j) i)).re ≤ 1/(sectorRank hψ D j : ℝ) := by
    obtain ⟨b,hb⟩ := (firstConfigEquiv E).surjective
      (fun i => hitValue (normalizedSector hψ D j) i)
    rw [← hb, fiveMarginal_eq_reduced]
    exact rotatedSector_five_diagonal_bound hψ D E j _
      (localEigenbasis_unitary (normalizedSector hψ D j)) b
  rw [hE] at hbound
  refine hbound.trans ?_
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7)
  exact_mod_cast hr

end

end AME113Results.ParentBornMeasurement
