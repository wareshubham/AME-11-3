import AME113Results.ParentGroundAlgebra
import AME113Results.ParentFiniteSectors
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The finite-dimensional commutative C-star algebra obtained from the physical ground space. -/

namespace AME113Results.ParentSectorAlgebra

open OpenQuantumProblem35 Finset ParentHamiltonianPhysical ParentGroundAlgebra
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

theorem fiveAction_zero (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    fiveAction ψ π 0 = 0 := by
  funext x
  simp [fiveAction]

theorem fiveAction_one (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    fiveAction ψ π 1 = fun x => ψ x := by
  classical
  funext x
  obtain ⟨⟨a, b⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
  simp [Matrix.one_apply]

theorem fiveAction_add (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (A B : Matrix (Config 5 3) (Config 5 3) ℂ) :
    fiveAction ψ π (A + B) = fiveAction ψ π A + fiveAction ψ π B := by
  funext x
  simp [fiveAction, add_mul, sum_add_distrib]

theorem fiveAction_smul (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (c : ℂ) (A : Matrix (Config 5 3) (Config 5 3) ℂ) :
    fiveAction ψ π (c • A) = c • fiveAction ψ π A := by
  funext x
  simp [fiveAction, mul_assoc, mul_sum]

theorem source_mem_groundSpace {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    (fun x => ψ x) ∈ groundSpace ψ := parentHamiltonian_mulVec_state hψ

/-- Matrices whose physical local action belongs to the actual Hamiltonian kernel. -/
def groundMatrixAlgebra {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    StarSubalgebra ℂ (Matrix (Config 5 3) (Config 5 3) ℂ) where
  carrier := {A | fiveAction ψ (cutPermutation D) A ∈ groundSpace ψ}
  zero_mem' := by rw [Set.mem_ofPred_eq, fiveAction_zero]; exact (groundSpace ψ).zero_mem
  one_mem' := by rw [Set.mem_ofPred_eq, fiveAction_one]; exact source_mem_groundSpace hψ
  add_mem' := by
    intro A B hA hB
    change fiveAction ψ (cutPermutation D) (A + B) ∈ groundSpace ψ
    rw [fiveAction_add]
    exact (groundSpace ψ).add_mem hA hB
  mul_mem' := by
    intro A B hA hB
    change fiveAction ψ (cutPermutation D) (A * B) ∈ groundSpace ψ
    let u : groundSpace ψ := ⟨fiveAction ψ (cutPermutation D) A, hA⟩
    let v : groundSpace ψ := ⟨fiveAction ψ (cutPermutation D) B, hB⟩
    have h := cutProduct_mem_groundSpace hψ D u v
    simpa only [cutProduct, u, v, fiveRepresentative_fiveAction hψ] using h
  algebraMap_mem' := by
    intro c
    change fiveAction ψ (cutPermutation D)
      (algebraMap ℂ (Matrix (Config 5 3) (Config 5 3) ℂ) c) ∈ groundSpace ψ
    rw [Algebra.algebraMap_eq_smul_one, fiveAction_smul, fiveAction_one]
    exact (groundSpace ψ).smul_mem c (source_mem_groundSpace hψ)
  star_mem' := by
    intro A hA
    change fiveAction ψ (cutPermutation D) Aᴴ ∈ groundSpace ψ
    let u : groundSpace ψ := ⟨fiveAction ψ (cutPermutation D) A, hA⟩
    have h := cutAdjoint_mem_groundSpace hψ D u
    simpa only [cutAdjoint, u, fiveRepresentative_fiveAction hψ] using h

theorem groundMatrixAlgebra_mul_comm {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (A B : groundMatrixAlgebra hψ D) : A * B = B * A := by
  apply Subtype.ext
  change A.val * B.val = B.val * A.val
  let u : groundSpace ψ := ⟨fiveAction ψ (cutPermutation D) A.val, A.property⟩
  let v : groundSpace ψ := ⟨fiveAction ψ (cutPermutation D) B.val, B.property⟩
  have h := ground_representatives_commute hψ D u v
  simpa only [u, v, fiveRepresentative_fiveAction hψ] using h.eq

instance groundMatrixAlgebra_finiteDimensional {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) : FiniteDimensional ℂ (groundMatrixAlgebra hψ D) :=
  inferInstanceAs (FiniteDimensional ℂ (groundMatrixAlgebra hψ D).toSubalgebra)

instance groundMatrixAlgebra_closed {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) : IsClosed (groundMatrixAlgebra hψ D : Set (Matrix (Config 5 3) (Config 5 3) ℂ)) :=
  (groundMatrixAlgebra hψ D).toSubalgebra.toSubmodule.closed_of_finiteDimensional

/-- The topology and star algebra structure are inherited from physical matrices. -/
instance groundMatrixAlgebra_commCStarAlgebra {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) : CommCStarAlgebra (groundMatrixAlgebra hψ D) where
  mul_comm := groundMatrixAlgebra_mul_comm hψ D

/-- The finite physical sector labels are the characters of the derived ground algebra. -/
abbrev Sector {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :=
  WeakDual.characterSpace ℂ (groundMatrixAlgebra hψ D)

/-- The actual matrix projection associated with a ground sector in this cut. -/
def sectorMatrix {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) (j : Sector hψ D) :
    Matrix (Config 5 3) (Config 5 3) ℂ :=
  (ParentFiniteSectors.sectorProjection (groundMatrixAlgebra hψ D) j).val

theorem sectorMatrix_isStarProjection {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) : IsStarProjection (sectorMatrix hψ D j) := by
  exact (ParentFiniteSectors.sectorProjection_isStarProjection (groundMatrixAlgebra hψ D) j).map
    (groundMatrixAlgebra hψ D).subtype

theorem sectorMatrix_hermitian {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) : (sectorMatrix hψ D j)ᴴ = sectorMatrix hψ D j :=
  (sectorMatrix_isStarProjection hψ D j).isSelfAdjoint

theorem sectorMatrix_ne_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) : sectorMatrix hψ D j ≠ 0 := by
  intro h
  apply ParentFiniteSectors.sectorProjection_ne_zero (groundMatrixAlgebra hψ D) j
  exact Subtype.ext h

theorem sum_sectorMatrix {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    ∑ j : Sector hψ D, sectorMatrix hψ D j = 1 := by
  have h := congrArg (groundMatrixAlgebra hψ D).subtype
    (ParentFiniteSectors.sum_sectorProjection (groundMatrixAlgebra hψ D))
  simpa only [map_sum, map_one, StarSubalgebra.coe_subtype, sectorMatrix] using h

/-- The unnormalized physical sector vector. -/
def sectorVector {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) (j : Sector hψ D) :
    groundSpace ψ :=
  ⟨fiveAction ψ (cutPermutation D) (sectorMatrix hψ D j),
    (ParentFiniteSectors.sectorProjection (groundMatrixAlgebra hψ D) j).property⟩

/-- Matrix rank is an actual natural number, and an idempotent's trace equals it. -/
theorem projector_trace_eq_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P * P = P) : Matrix.trace P = (Matrix.rank P : ℂ) := by
  have hL : IsIdempotentElem (Matrix.toLinAlgEquiv' (R := ℂ) P) := by
    change Matrix.toLinAlgEquiv' P * Matrix.toLinAlgEquiv' P = Matrix.toLinAlgEquiv' P
    rw [← map_mul, hP]
  have h := LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hL)
  change LinearMap.trace ℂ _ (Matrix.toLin' P) = (Matrix.rank P : ℂ) at h
  rwa [Matrix.trace_toLin'_eq] at h

def sectorRank {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) (j : Sector hψ D) : ℕ :=
  Matrix.rank (sectorMatrix hψ D j)

theorem sectorMatrix_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    Matrix.trace (sectorMatrix hψ D j) = (sectorRank hψ D j : ℂ) :=
  projector_trace_eq_rank _ (sectorMatrix_isStarProjection hψ D j).isIdempotentElem

theorem sectorRank_pos {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) : 0 < sectorRank hψ D j := by
  by_contra hn
  have hz : sectorRank hψ D j = 0 := Nat.eq_zero_of_not_pos hn
  have htrace : Matrix.trace (sectorMatrix hψ D j) = 0 := by
    rw [sectorMatrix_trace, hz, Nat.cast_zero]
  have hp := (sectorMatrix_isStarProjection hψ D j).isIdempotentElem
  have hL : IsIdempotentElem (Matrix.toLinAlgEquiv' (R := ℂ) (sectorMatrix hψ D j)) := by
    change Matrix.toLinAlgEquiv' _ * Matrix.toLinAlgEquiv' _ = Matrix.toLinAlgEquiv' _
    rw [← map_mul, hp]
  have hzL := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hL
    (by
      change LinearMap.trace ℂ _ (Matrix.toLin' (sectorMatrix hψ D j)) = 0
      rwa [Matrix.trace_toLin'_eq])
  apply sectorMatrix_ne_zero hψ D j
  apply Matrix.toLinAlgEquiv'.injective
  simpa only [map_zero] using hzL

theorem sum_sectorRank {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) :
    ∑ j : Sector hψ D, sectorRank hψ D j = 243 := by
  have h := congrArg Matrix.trace (sum_sectorMatrix hψ D)
  rw [Matrix.trace_sum, Matrix.trace_one, card_config] at h
  simp only [sectorMatrix_trace] at h
  exact_mod_cast h

theorem sectorVector_norm_sq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    star (sectorVector hψ D j).val ⬝ᵥ (sectorVector hψ D j).val =
      (sectorRank hψ D j : ℂ) / 243 := by
  change star (fiveAction ψ (cutPermutation D) (sectorMatrix hψ D j)) ⬝ᵥ
    fiveAction ψ (cutPermutation D) (sectorMatrix hψ D j) = _
  rw [fiveAction_inner hψ, sectorMatrix_hermitian hψ D j,
    (sectorMatrix_isStarProjection hψ D j).isIdempotentElem, sectorMatrix_trace]
  ring

theorem sectorMatrix_orthogonal {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) {i j : Sector hψ D} (hij : i ≠ j) :
    sectorMatrix hψ D i * sectorMatrix hψ D j = 0 := by
  have h := congrArg (groundMatrixAlgebra hψ D).subtype
    (ParentFiniteSectors.sectorProjection_mul_eq_zero (groundMatrixAlgebra hψ D) hij)
  simpa only [map_mul, map_zero, StarSubalgebra.coe_subtype, sectorMatrix] using h

theorem sectorVector_orthogonal {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) {i j : Sector hψ D} (hij : i ≠ j) :
    star (sectorVector hψ D i).val ⬝ᵥ (sectorVector hψ D j).val = 0 := by
  change star (fiveAction ψ (cutPermutation D) (sectorMatrix hψ D i)) ⬝ᵥ
    fiveAction ψ (cutPermutation D) (sectorMatrix hψ D j) = _
  rw [fiveAction_inner hψ, sectorMatrix_hermitian hψ D i,
    sectorMatrix_orthogonal hψ D hij, Matrix.trace_zero, mul_zero]

end

end AME113Results.ParentSectorAlgebra
