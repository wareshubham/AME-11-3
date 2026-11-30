import AME113.Marginals
import AME113Results.ConditionalProjectors
import AME113Results.SixSiteCuts
import AME113Results.ParentSwapPositivity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The physical six-site parent projectors

The definitions in this file are made directly from the amplitudes of an
eleven-qutrit state.  The AME marginal equations prove that the operators are
orthogonal projections and that they fix the original state.  In particular,
the projection identities are conclusions, not additional data in the input.
-/

namespace AME113Results.ParentHamiltonianPhysical

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix ComplexOrder

/-- A set of six of the eleven physical sites. -/
abbrev SixSet := SixSiteCuts.Cut

theorem complement_card (D : SixSet) : D.valᶜ.card = 5 := by
  rw [Finset.card_compl, Fintype.card_fin, D.property]

/-- A coordinate ordering whose last six sites are exactly the selected set. -/
noncomputable def cutPermutation (D : SixSet) : Equiv.Perm (Fin 11) :=
  Classical.choose (AME113.exists_perm_of_card_eq_five D.valᶜ (complement_card D))

theorem cutPermutation_spec (D : SixSet) (i : Fin 11) :
    (cutPermutation D i).val < 5 ↔ i ∉ D.val := by
  simpa only [cutPermutation, Finset.mem_compl] using
    Classical.choose_spec (AME113.exists_perm_of_card_eq_five D.valᶜ (complement_card D)) i

/-- The unscaled six-by-five Schmidt matrix in the chosen coordinate ordering. -/
noncomputable def sixColumnMatrix (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    Matrix (Config 6 3) (Config 5 3) ℂ :=
  fun b a => ψ (AME113.splitEquiv π (a, b))

/-- The actual reduced density matrix on the six-site side of the cut. -/
noncomputable def sixMarginal (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    Matrix (Config 6 3) (Config 6 3) ℂ :=
  sixColumnMatrix ψ π * (sixColumnMatrix ψ π)ᴴ

theorem sixMarginal_apply (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (b c : Config 6 3) :
    sixMarginal ψ π b c =
      ∑ a : Config 5 3,
        ψ (AME113.splitEquiv π (a, b)) * star (ψ (AME113.splitEquiv π (a, c))) := by
  rfl

/-- The AME equation gives the exact Gram matrix of the six-site Schmidt columns. -/
theorem sixColumnMatrix_gram {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) :
    (sixColumnMatrix ψ π)ᴴ * sixColumnMatrix ψ π =
      (243 : ℂ)⁻¹ • (1 : Matrix (Config 5 3) (Config 5 3) ℂ) := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sixColumnMatrix,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  simp_rw [mul_comm (star (ψ (AME113.splitEquiv π (a, _))))]
  rw [AME113.ame_entry hψ π b a]
  by_cases hab : a = b <;> simp [hab, eq_comm]

/-- `243 ρ_D`, before adjoining the identity on the other five sites. -/
noncomputable def sixSupport (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    Matrix (Config 6 3) (Config 6 3) ℂ :=
  (243 : ℂ) • sixMarginal ψ π

theorem sixSupport_hermitian (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    (sixSupport ψ π)ᴴ = sixSupport ψ π := by
  simp [sixSupport, sixMarginal, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]

theorem sixSupport_idempotent {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) :
    sixSupport ψ π * sixSupport ψ π = sixSupport ψ π := by
  let K := sixColumnMatrix ψ π
  have hK : Kᴴ * K = (243 : ℂ)⁻¹ • (1 : Matrix (Config 5 3) (Config 5 3) ℂ) :=
    sixColumnMatrix_gram hψ π
  change ((243 : ℂ) • (K * Kᴴ)) * ((243 : ℂ) • (K * Kᴴ)) = _
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have he : K * Kᴴ * (K * Kᴴ) = K * (Kᴴ * K) * Kᴴ := by
    simp [Matrix.mul_assoc]
  rw [he, hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [smul_smul]
  norm_num [sixSupport, sixMarginal, K]

/-- The six-site support projection fixes every Schmidt column. -/
theorem sixSupport_mul_sixColumnMatrix {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) :
    sixSupport ψ π * sixColumnMatrix ψ π = sixColumnMatrix ψ π := by
  unfold sixSupport sixMarginal
  rw [Matrix.smul_mul, Matrix.mul_assoc, sixColumnMatrix_gram hψ π,
    Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

theorem sixSupport_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) : Matrix.trace (sixSupport ψ π) = 243 := by
  unfold sixSupport sixMarginal
  rw [Matrix.trace_smul, Matrix.trace_mul_comm, sixColumnMatrix_gram hψ π,
    Matrix.trace_smul, Matrix.trace_one]
  norm_num [card_config]

/-- Tensor a six-site matrix with the identity on the other five sites. -/
noncomputable def liftSix (π : Equiv.Perm (Fin 11))
    (P : Matrix (Config 6 3) (Config 6 3) ℂ) :
    Matrix (Config 11 3) (Config 11 3) ℂ :=
  fun x y =>
    let u := (AME113.splitEquiv π).symm x
    let v := (AME113.splitEquiv π).symm y
    if u.1 = v.1 then P u.2 v.2 else 0

@[simp] theorem liftSix_apply_split (π : Equiv.Perm (Fin 11))
    (P : Matrix (Config 6 3) (Config 6 3) ℂ)
    (a c : Config 5 3) (b d : Config 6 3) :
    liftSix π P (AME113.splitEquiv π (a, b)) (AME113.splitEquiv π (c, d)) =
      if a = c then P b d else 0 := by
  simp [liftSix]

theorem liftSix_mul (π : Equiv.Perm (Fin 11))
    (P Q : Matrix (Config 6 3) (Config 6 3) ℂ) :
    liftSix π (P * Q) = liftSix π P * liftSix π Q := by
  classical
  ext x y
  obtain ⟨⟨a, b⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
  obtain ⟨⟨c, d⟩, rfl⟩ := (AME113.splitEquiv π).surjective y
  rw [Matrix.mul_apply, AME113.sum_split π]
  simp only [liftSix_apply_split]
  by_cases hac : a = c
  · subst c
    simp [Matrix.mul_apply, ite_mul, mul_ite, eq_comm]
  · simp [ite_mul, mul_ite, hac, eq_comm]

theorem liftSix_conjTranspose (π : Equiv.Perm (Fin 11))
    (P : Matrix (Config 6 3) (Config 6 3) ℂ) :
    liftSix π Pᴴ = (liftSix π P)ᴴ := by
  classical
  ext x y
  obtain ⟨⟨a, b⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
  obtain ⟨⟨c, d⟩, rfl⟩ := (AME113.splitEquiv π).surjective y
  by_cases hac : a = c <;> simp [Matrix.conjTranspose_apply, hac, eq_comm]

theorem liftSix_one (π : Equiv.Perm (Fin 11)) :
    liftSix π (1 : Matrix (Config 6 3) (Config 6 3) ℂ) = 1 := by
  classical
  ext x y
  obtain ⟨⟨a, b⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
  obtain ⟨⟨c, d⟩, rfl⟩ := (AME113.splitEquiv π).surjective y
  by_cases hac : a = c <;> by_cases hbd : b = d <;>
    simp [Matrix.one_apply, Prod.ext_iff, hac, hbd]

theorem liftSix_smul (π : Equiv.Perm (Fin 11)) (z : ℂ)
    (P : Matrix (Config 6 3) (Config 6 3) ℂ) :
    liftSix π (z • P) = z • liftSix π P := by
  classical
  ext x y
  simp [liftSix]

/-- The lifted operator acts independently in every five-site coordinate block. -/
theorem liftSix_mulVec (π : Equiv.Perm (Fin 11))
    (P : Matrix (Config 6 3) (Config 6 3) ℂ) (v : Config 11 3 → ℂ)
    (a : Config 5 3) (b : Config 6 3) :
    (liftSix π P *ᵥ v) (AME113.splitEquiv π (a, b)) =
      ∑ c : Config 6 3, P b c * v (AME113.splitEquiv π (a, c)) := by
  classical
  change (∑ x : Config 11 3,
    liftSix π P (AME113.splitEquiv π (a, b)) x * v x) = _
  rw [AME113.sum_split π]
  simp [ite_mul]

theorem liftSix_trace (π : Equiv.Perm (Fin 11))
    (P : Matrix (Config 6 3) (Config 6 3) ℂ) :
    Matrix.trace (liftSix π P) = 243 * Matrix.trace P := by
  change (∑ x : Config 11 3, liftSix π P x x) = _
  rw [AME113.sum_split π]
  simp [Matrix.trace, nsmul_eq_mul]

/-- The physical parent projector `243 ρ_D ⊗ I_{Dᶜ}`. -/
noncomputable def parentProjector (ψ : StateVector 11 3) (D : SixSet) :
    Matrix (Config 11 3) (Config 11 3) ℂ :=
  liftSix (cutPermutation D) (sixSupport ψ (cutPermutation D))

theorem parentProjector_hermitian (ψ : StateVector 11 3) (D : SixSet) :
    (parentProjector ψ D)ᴴ = parentProjector ψ D := by
  rw [parentProjector, ← liftSix_conjTranspose, sixSupport_hermitian]

theorem parentProjector_idempotent {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    parentProjector ψ D * parentProjector ψ D = parentProjector ψ D := by
  rw [parentProjector, ← liftSix_mul, sixSupport_idempotent hψ]

theorem parentProjector_orthogonal {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    IsOrthogonalProjector (parentProjector ψ D) :=
  ⟨parentProjector_hermitian ψ D, parentProjector_idempotent hψ D⟩

theorem parentProjector_isStarProjection {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) : IsStarProjection (parentProjector ψ D) :=
  ⟨parentProjector_idempotent hψ D, parentProjector_hermitian ψ D⟩

theorem parentProjector_trace {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    Matrix.trace (parentProjector ψ D) = 59049 := by
  rw [parentProjector, liftSix_trace, sixSupport_trace hψ]
  norm_num

theorem parentPenalty_posSemidef {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    (1 - parentProjector ψ D).PosSemidef :=
  ParentSwapPositivity.projection_posSemidef (parentProjector_isStarProjection hψ D).one_sub

/-- Every physical parent projector fixes the original AME state. -/
theorem parentProjector_mulVec_state {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    parentProjector ψ D *ᵥ (fun x => ψ x) = (fun x => ψ x) := by
  funext x
  obtain ⟨⟨a, b⟩, rfl⟩ := (AME113.splitEquiv (cutPermutation D)).surjective x
  rw [parentProjector, liftSix_mulVec]
  exact congrFun (congrFun (sixSupport_mul_sixColumnMatrix hψ (cutPermutation D)) b) a

/-- The normalized physical parent Hamiltonian appearing in PG-07. -/
noncomputable def parentHamiltonian (ψ : StateVector 11 3) :
    Matrix (Config 11 3) (Config 11 3) ℂ :=
  (462 : ℂ)⁻¹ • ∑ D : SixSet, (1 - parentProjector ψ D)

theorem parentHamiltonian_hermitian (ψ : StateVector 11 3) :
    (parentHamiltonian ψ)ᴴ = parentHamiltonian ψ := by
  simp [parentHamiltonian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_sub, parentProjector_hermitian]

theorem parentHamiltonian_posSemidef {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    (parentHamiltonian ψ).PosSemidef := by
  have hs := Matrix.posSemidef_sum univ (fun D _ => parentPenalty_posSemidef hψ D)
  exact hs.smul (by norm_num [Complex.nonneg_iff] : (0 : ℂ) ≤ (462 : ℂ)⁻¹)

/-- The actual Hamiltonian annihilates its AME source state. -/
theorem parentHamiltonian_mulVec_state {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    parentHamiltonian ψ *ᵥ (fun x => ψ x) = 0 := by
  classical
  have hD (D : SixSet) :
      (1 - parentProjector ψ D) *ᵥ (fun x => ψ x) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, parentProjector_mulVec_state hψ, sub_self]
  rw [parentHamiltonian, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [hD, sum_const_zero, smul_zero]

/-- Zero energy is equivalent to satisfying every physical parent constraint. -/
theorem parentHamiltonian_mulVec_eq_zero_iff {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (v : Config 11 3 → ℂ) :
    parentHamiltonian ψ *ᵥ v = 0 ↔ ∀ D : SixSet, parentProjector ψ D *ᵥ v = v := by
  classical
  constructor
  · intro hv
    have hsum : (∑ D : SixSet, (1 - parentProjector ψ D)) *ᵥ v = 0 := by
      rw [parentHamiltonian, Matrix.smul_mulVec] at hv
      exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
    have hquad : (∑ D : SixSet, star v ⬝ᵥ ((1 - parentProjector ψ D) *ᵥ v)) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, hsum, dotProduct_zero]
    have hall := (sum_eq_zero_iff_of_nonneg
      (fun D _ => (parentPenalty_posSemidef hψ D).dotProduct_mulVec_nonneg v)).mp hquad
    intro D
    have hz := (ParentSwapPositivity.projection_quadratic_zero_iff
      (parentProjector_isStarProjection hψ D).one_sub v).mp (hall D (mem_univ D))
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hz
    exact (sub_eq_zero.mp hz).symm
  · intro hv
    have hD (D : SixSet) : (1 - parentProjector ψ D) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]
    rw [parentHamiltonian, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp only [hD, sum_const_zero, smul_zero]

/-- The kernel of the actual normalized parent Hamiltonian. -/
noncomputable def groundSpace (ψ : StateVector 11 3) : Submodule ℂ (Config 11 3 → ℂ) :=
  LinearMap.ker (Matrix.toLin' (parentHamiltonian ψ))

theorem mem_groundSpace_iff {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (v : Config 11 3 → ℂ) :
    v ∈ groundSpace ψ ↔ ∀ D : SixSet, parentProjector ψ D *ᵥ v = v :=
  parentHamiltonian_mulVec_eq_zero_iff hψ v

/-- Apply a five-site matrix in the chosen physical split to the source state. -/
noncomputable def fiveAction (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (A : Matrix (Config 5 3) (Config 5 3) ℂ) : Config 11 3 → ℂ :=
  fun x =>
    let p := (AME113.splitEquiv π).symm x
    ∑ c, A p.1 c * ψ (AME113.splitEquiv π (c, p.2))

@[simp] theorem fiveAction_split (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (A : Matrix (Config 5 3) (Config 5 3) ℂ) (a : Config 5 3) (b : Config 6 3) :
    fiveAction ψ π A (AME113.splitEquiv π (a, b)) =
      ∑ c, A a c * ψ (AME113.splitEquiv π (c, b)) := by
  simp [fiveAction]

/-- The unique candidate for the five-site representative of a full vector. -/
noncomputable def fiveRepresentative (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (v : Config 11 3 → ℂ) : Matrix (Config 5 3) (Config 5 3) ℂ :=
  fun a c => 243 * ∑ b : Config 6 3,
    v (AME113.splitEquiv π (a, b)) * star (ψ (AME113.splitEquiv π (c, b)))

/-- Reconstructing the five-site representative is exactly the parent projection. -/
theorem fiveAction_fiveRepresentative (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (v : Config 11 3 → ℂ) :
    fiveAction ψ π (fiveRepresentative ψ π v) = liftSix π (sixSupport ψ π) *ᵥ v := by
  funext x
  obtain ⟨⟨a, b⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
  rw [fiveAction_split, liftSix_mulVec]
  simp only [fiveRepresentative, sixSupport, sixMarginal_apply,
    Matrix.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro c _
  ring

/-- The AME marginal equations make the five-site action injective. -/
theorem fiveRepresentative_fiveAction {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (A : Matrix (Config 5 3) (Config 5 3) ℂ) :
    fiveRepresentative ψ π (fiveAction ψ π A) = A := by
  classical
  ext a c
  simp only [fiveRepresentative, fiveAction_split, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum, AME113.ame_entry hψ π]
  simp
  ring

theorem fiveAction_injective {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) : Function.Injective (fiveAction ψ π) := by
  intro A B h
  have hh := congrArg (fiveRepresentative ψ π) h
  simpa only [fiveRepresentative_fiveAction hψ] using hh

/-- Every ground vector has its canonical five-site representative at every cut. -/
theorem ground_fiveRepresentative {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (v : groundSpace ψ) (D : SixSet) :
    fiveAction ψ (cutPermutation D)
      (fiveRepresentative ψ (cutPermutation D) v.val) = v.val := by
  rw [fiveAction_fiveRepresentative]
  exact (mem_groundSpace_iff hψ v.val).mp v.property D

end AME113Results.ParentHamiltonianPhysical
