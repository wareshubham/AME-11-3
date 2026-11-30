import AME113Results.ParentHamiltonianPhysical
import AME113Results.ASMixedSwap
import AME113Results.SharedQutritAlgebra
import AME113Results.CommutingProjectionBounds

/-!
# Physical parent-projector commutators

All operators here are constructed from the amplitude vector itself.  The edge
type is the actual graph of six-site subsets with a one-site intersection.
The normalized Hilbert--Schmidt energy uses dimension `3^11`, exactly as in
NC-06.  This file supplies the physical definitions and their exact matrix
identities; the density theorem requires the subsequent rounding argument.
-/

namespace AME113Results.ParentNoncommutationPhysical

open OpenQuantumProblem35 Finset SixSiteCuts ParentHamiltonianPhysical
open scoped BigOperators Matrix

noncomputable section

set_option maxRecDepth 8192

abbrev PhysicalMatrix := Matrix (Config 11 3) (Config 11 3) ℂ

/-- Squared Hilbert--Schmidt norm normalized by the full physical dimension. -/
def normalizedHSSquared (M : PhysicalMatrix) : ℝ :=
  (∑ x, ∑ y, ‖M x y‖^2) / 177147

theorem physical_dimension : Fintype.card (Config 11 3) = 177147 := by
  simp [Config]

theorem normalizedHSSquared_nonneg (M : PhysicalMatrix) : 0 ≤ normalizedHSSquared M :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem normalizedHSSquared_eq_zero_iff (M : PhysicalMatrix) :
    normalizedHSSquared M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hs : (∑ x, ∑ y, ‖M x y‖^2) = 0 := by
      simpa only [normalizedHSSquared, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] using h
    ext x y
    have hx : (∑ y, ‖M x y‖^2) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp hs x (mem_univ _)
    have hy : ‖M x y‖^2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hx y (mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
  · rintro rfl
    simp [normalizedHSSquared]

theorem normalizedHSSquared_neg (M : PhysicalMatrix) :
    normalizedHSSquared (-M) = normalizedHSSquared M := by
  simp [normalizedHSSquared]

/-- Matrix-trace form of the same normalized Hilbert--Schmidt energy. -/
theorem normalizedHSSquared_eq_trace (M : PhysicalMatrix) :
    normalizedHSSquared M = (Matrix.trace (Mᴴ*M)).re / 177147 := by
  rw [Matrix.trace_mul_comm, AS.trace_mul_conjTranspose]
  rfl

/-- The actual ordered commutator of two six-site parents. -/
def parentCommutator (ψ : StateVector 11 3) (B C : Cut) : PhysicalMatrix :=
  parentProjector ψ B * parentProjector ψ C - parentProjector ψ C * parentProjector ψ B

def parentCommutatorEnergy (ψ : StateVector 11 3) (B C : Cut) : ℝ :=
  normalizedHSSquared (parentCommutator ψ B C)

theorem parentCommutatorEnergy_nonneg (ψ : StateVector 11 3) (B C : Cut) :
    0 ≤ parentCommutatorEnergy ψ B C := normalizedHSSquared_nonneg _

theorem parentCommutatorEnergy_symm (ψ : StateVector 11 3) (B C : Cut) :
    parentCommutatorEnergy ψ B C = parentCommutatorEnergy ψ C B := by
  have h : parentCommutator ψ B C = -parentCommutator ψ C B := by
    unfold parentCommutator
    abel
  unfold parentCommutatorEnergy
  rw [h, normalizedHSSquared_neg]

theorem parentCommutatorEnergy_eq_zero_iff (ψ : StateVector 11 3) (B C : Cut) :
    parentCommutatorEnergy ψ B C = 0 ↔
      Commute (parentProjector ψ B) (parentProjector ψ C) := by
  rw [parentCommutatorEnergy, normalizedHSSquared_eq_zero_iff, parentCommutator,
    sub_eq_zero]
  rfl

/-- The two alternating physical trace moments determine the commutator
energy, with all projection identities derived from the AME hypothesis. -/
theorem parentCommutatorEnergy_eq_moments {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B C : Cut) :
    parentCommutatorEnergy ψ B C = (2/177147) *
      ((Matrix.trace (parentProjector ψ B * parentProjector ψ C)).re -
        (Matrix.trace (parentProjector ψ B * parentProjector ψ C *
          parentProjector ψ B * parentProjector ψ C)).re) := by
  have h := SharedQutritAlgebra.projection_commutator_trace
    (parentProjector ψ B) (parentProjector ψ C)
    (parentProjector_hermitian ψ B) (parentProjector_hermitian ψ C)
    (parentProjector_idempotent hψ B) (parentProjector_idempotent hψ C)
  rw [parentCommutatorEnergy, normalizedHSSquared_eq_trace, parentCommutator, h]
  norm_num [Complex.mul_re, Complex.sub_re]
  ring

/-- Energy on an unordered physical one-overlap pair. -/
def edgeEnergy (ψ : StateVector 11 3) (e : Edge) : ℝ :=
  parentCommutatorEnergy ψ (first e) (second e)

/-- Exactly the pairs counted in the robust noncommutation statement. -/
def largeEdges (ψ : StateVector 11 3) : Finset Edge :=
  univ.filter fun e => (2 / 125423842527 : ℝ) < edgeEnergy ψ e

theorem edgeEnergy_nonneg (ψ : StateVector 11 3) (e : Edge) : 0 ≤ edgeEnergy ψ e :=
  parentCommutatorEnergy_nonneg ψ (first e) (second e)

theorem large_edge_noncommuting (ψ : StateVector 11 3) {e : Edge} (he : e ∈ largeEdges ψ) :
    ¬ Commute (parentProjector ψ (first e)) (parentProjector ψ (second e)) := by
  intro hc
  have hz := (parentCommutatorEnergy_eq_zero_iff ψ (first e) (second e)).mpr hc
  have hp := (mem_filter.mp he).2
  change (2 / 125423842527 : ℝ) < parentCommutatorEnergy ψ (first e) (second e) at hp
  rw [hz] at hp
  norm_num at hp

end
end AME113Results.ParentNoncommutationPhysical
