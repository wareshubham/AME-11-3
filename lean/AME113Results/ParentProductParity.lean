import AME113Results.ParentAffineParity
import AME113Results.ProductParityConjugation
import AME113Results.FourierRobustDensity

/-! Physical product parity construction from the actual five small overlap deficits. -/

namespace AME113Results.ParentProductParity

open OpenQuantumProblem35 SixSiteCuts ParentQuantumBlocks ParentBlockBasis ParentLocalDephasing
open ParentParityCoordinates ParentAffineParity QutritLatinAssignment QutritBlockRounding
open ProductParityConjugation ApproximateProductParity ProductUnitaryAlgebra ParentCommutatorGram
open Finset
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

def assembledBases (W : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ)
    (k : Fin 11) (E : Matrix.unitaryGroup (Fin 3) ℂ) :
    Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ := fun i =>
  (if i = k then star E else 1)*Matrix.UnitaryGroup.transpose (W i)

theorem assembledBases_state (ψ : StateVector 11 3)
    (W : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) (k : Fin 11)
    (E : Matrix.unitaryGroup (Fin 3) ℂ) :
    matrixAct (tensorUnitary (assembledBases W k E)) ψ =
      productBasisTransform (singleSiteBasis k (star E))
        (productBasisTransform (transposedBases W) ψ) := by
  let R : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ := fun i => if i = k then star E else 1
  let T : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ := fun i => Matrix.UnitaryGroup.transpose (W i)
  have hR : (fun i => (R i : QutritMatrix)) = singleSiteBasis k (star E) := by
    funext i
    dsimp only [R,singleSiteBasis]
    split_ifs <;> rfl
  change matrixAct (productMatrix (fun i => (R i : QutritMatrix)*(T i : QutritMatrix))) ψ = _
  rw [← productMatrix_mul,hR,← matrixAct_mul]
  rfl

/-- This constructs a genuine phased product of six exact clock-spectrum
qutrit unitaries from the physical AME overlaps. No parity operator or Latin
assignment is assumed. -/
theorem exists_product_parity {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (η : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η < 1)
    (hsmall : 810*η/(1-η) ≤ 1/1000)
    (hsep : (98*(810*η/(1-η)))^2+(810*η/(1-η))^2 < 1)
    (hδ : ∀ i : Fin 5, gramDeficit ψ B (otherSites B k hk i)
      (mem_of_mem_erase (otherSites B k hk i).property) ≤ η) :
    ∃ p : Data ζ B, (stateError (p.unitary hζ.pow_eq_one) ψ)^2 ≤
      (810*η/(1-η))/81+7203*(810*η/(1-η))^2 := by
  obtain ⟨W,hW⟩ := exists_small_block_basis hψ B k hk η hη₁ hδ
  let χ := productBasisTransform (transposedBases W) ψ
  have hχ : IsAME χ := isAME_productBasisTransform hψ _ (transposedBases_unitary W)
  have hv : 0 ≤ 810*η/(1-η) := div_nonneg (mul_nonneg (by norm_num) hη₀) (by linarith)
  obtain ⟨E,f,a,ha,hf,hmass⟩ := exists_affine_block_rounding
    (parentBlock χ B k hk) (parentBlock_positive χ B k hk) (parentBlock_trace hχ B k hk)
    (parentBlock_line_sum hχ B k hk) (810*η/(1-η)) hv hsmall hsep hW
  let p := conjugatedData hζ.pow_eq_one B (f 0) (cutSlopes B k hk a)
    (cutSlopes_nonzero B k hk a ha) (cutSlopes_outside B k hk a) (assembledBases W k E)
  refine ⟨p,?_⟩
  have herr := affine_phase_error hχ hζ B k hk E a f hf
  change (stateError ((conjugatedData hζ.pow_eq_one B (f 0) (cutSlopes B k hk a)
    (cutSlopes_nonzero B k hk a ha) (cutSlopes_outside B k hk a)
      (assembledBases W k E)).unitary hζ.pow_eq_one) ψ)^2 ≤ _
  rw [conjugatedData_error,assembledBases_state]
  change ‖matrixAct (DiagonalTernaryParity.phaseMatrix ζ (f 0) (cutSlopes B k hk a))
      (productBasisTransform (singleSiteBasis k (star E)) χ)-
        productBasisTransform (singleSiteBasis k (star E)) χ‖^2 ≤ _
  rw [herr]
  nlinarith [hmass]

/-- The published threshold gives the required squared vector error without
any additional analytic or rounding hypotheses. -/
theorem exists_product_parity_at_threshold {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (hδ : ∀ i : Fin 5, gramDeficit ψ B (otherSites B k hk i)
      (mem_of_mem_erase (otherSites B k hk i).property) ≤ 1/4645327501) :
    ∃ p : Data ζ B, (stateError (p.unitary hζ.pow_eq_one) ψ)^2 ≤
      12*(1/4645327501 : ℝ)/(1-1/4645327501) := by
  obtain ⟨p,hp⟩ := exists_product_parity hψ hζ B k hk (1/4645327501)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ
  refine ⟨p,hp.trans ?_⟩
  norm_num

end
end AME113Results.ParentProductParity
