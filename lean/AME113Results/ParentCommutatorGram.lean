import AME113Results.ParentChoiGram
import AME113Results.ChoiAlternatingTrace
import AME113Results.ChoiSchwarz

/-!
# The physical shared-qutrit Gram deficit identity

The normalized Choi Gram is constructed from the actual AME amplitudes.  Its
trace and the alternating physical trace are computed here, giving precisely
the commutator-energy normalization used by NC-06.
-/

namespace AME113Results.ParentCommutatorGram

open OpenQuantumProblem35 SixSiteCuts ParentHamiltonianPhysical ParentOverlapMoment
open ParentChoiGram ParentNoncommutationPhysical ComplementaryChoiGram
open SharedSiteTrace ChoiAlternatingTrace Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- Gram for normalized Hilbert--Schmidt inner products on input and output. -/
def parentGram (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (729 : ℂ) • gramMatrix (leftMarginal (tripartiteState ψ B i hi))

def gramDeficit (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : ℝ :=
  3 - (Matrix.trace (parentGram ψ B i hi * parentGram ψ B i hi)).re

theorem parentGram_posSemidef (ψ : StateVector 11 3) (B : Cut)
    (i : Fin 11) (hi : i ∈ B.val) : (parentGram ψ B i hi).PosSemidef := by
  exact (gramMatrix_posSemidef _ (leftMarginal_hermitian _)).smul
    (by norm_num : (0 : ℂ) ≤ 729)

/-- The normalized physical Gram is bounded above by identity. -/
theorem parentGram_contraction {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (1-parentGram ψ B i hi).PosSemidef :=
  ChoiSchwarz.balanced_gram_contraction _ (traceInput_left_ame hψ B i hi)
    (sharedMarginal_ame hψ B i hi)

theorem leftMarginal_square_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    Matrix.trace (leftMarginal (tripartiteState ψ B i hi) *
      leftMarginal (tripartiteState ψ B i hi)) = (1/243 : ℂ) := by
  let e := ParentOverlapMoment.attach B.val i hi
  have he : leftMarginal (tripartiteState ψ B i hi) =
      (AS.reduced B.val ψ).submatrix e e := by
    ext a b
    exact (leftMarginal_eq ψ B i hi a b).symm
  rw [he, Matrix.submatrix_mul_equiv]
  change (∑ x, (AS.reduced B.val ψ * AS.reduced B.val ψ) (e x) (e x)) = _
  rw [e.sum_comp (fun x => (AS.reduced B.val ψ * AS.reduced B.val ψ) x x)]
  change Matrix.trace (AS.reduced B.val ψ * AS.reduced B.val ψ) = _
  rw [← AS.purity_eq_trace, ← AS.purity_compl B.val ψ, AS.purity_eq_trace]
  rw [AS.ame_reduced hψ B.valᶜ (by rw [complement_card B])]
  simp only [complement_card, Matrix.smul_mul, Matrix.mul_smul, one_mul,
    smul_smul, Matrix.trace_smul, Matrix.trace_one, AS.card_configOn, smul_eq_mul]
  norm_num

/-- The trace-three property follows from the actual flat Schmidt marginal. -/
theorem parentGram_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    Matrix.trace (parentGram ψ B i hi) = 3 := by
  rw [parentGram, Matrix.trace_smul, trace_gramMatrix, leftMarginal_square_trace hψ]
  norm_num

/-- Exact fourth-order moment for the actual two one-overlap parent matrices. -/
theorem parent_alternating_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    Matrix.trace (parentProjector ψ B * parentProjector ψ (neighbor B i hi) *
      parentProjector ψ B * parentProjector ψ (neighbor B i hi)) =
      6561 * Matrix.trace (parentGram ψ B i hi * parentGram ψ B i hi) := by
  let e := tripleEquiv B i hi
  have hre : Matrix.trace ((parentProjector ψ B * parentProjector ψ (neighbor B i hi) *
      parentProjector ψ B * parentProjector ψ (neighbor B i hi)).submatrix e e) =
      Matrix.trace (parentProjector ψ B * parentProjector ψ (neighbor B i hi) *
        parentProjector ψ B * parentProjector ψ (neighbor B i hi)) :=
    e.sum_comp (fun x => (parentProjector ψ B * parentProjector ψ (neighbor B i hi) *
      parentProjector ψ B * parentProjector ψ (neighbor B i hi)) x x)
  rw [← hre, ← Matrix.submatrix_mul_equiv _ _ e e e,
    ← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e]
  rw [parent_left_submatrix, parent_right_submatrix]
  simp only [liftLeft_smul, liftRight_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [balanced_alternating_trace _ (1/243) (traceInput_left_ame hψ B i hi)
    (traceInput_right_ame hψ B i hi)]
  simp only [parentGram, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

/-- The exact physical identity `‖[P_B,P_C]‖²τ = 2δ/27`. -/
theorem parent_commutator_energy_eq_gramDeficit {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    parentCommutatorEnergy ψ B (neighbor B i hi) = (2/27 : ℝ) * gramDeficit ψ B i hi := by
  rw [parentCommutatorEnergy_eq_moments hψ, parent_overlap_trace hψ,
    parent_alternating_trace hψ]
  norm_num [gramDeficit, Complex.mul_re]
  ring

theorem gramDeficit_nonneg {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : 0 ≤ gramDeficit ψ B i hi := by
  have h := parentCommutatorEnergy_nonneg ψ B (neighbor B i hi)
  rw [parent_commutator_energy_eq_gramDeficit hψ] at h
  linarith

end
end AME113Results.ParentCommutatorGram
