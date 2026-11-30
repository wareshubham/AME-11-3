import AME113Results.ChoiDephasingLoss

/-! Local dephasing bounds for the actual six-site AME support. -/

namespace AME113Results.ParentChoiDephasing

open OpenQuantumProblem35 SixSiteCuts ParentOverlapMoment ParentCommutatorGram
open ParentCartanDephasing ParentGramDirichlet QutritGramCenter
open QutritHermitianCoordinates QutritGramDirichlet QutritDephasingGap
open SharedSiteTrace ChoiDephasingLoss Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

@[simp] theorem offDiagonalEnergy_one (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    offDiagonalEnergy U 1 = 0 := by
  have hU : (U : QMat)ᴴ*(U : QMat) = 1 := Unitary.coe_star_mul_self U
  unfold offDiagonalEnergy
  rw [Matrix.mul_one,hU]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases h : a = b <;> simp [h]

theorem offDiagonalEnergy_augment {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (X : ι → QMat) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    (∑ k, augmentWeight w k*offDiagonalEnergy U (augmentMatrix X k)) =
      ∑ k, w k*offDiagonalEnergy U (X k) := by
  simp [Fintype.sum_option,augmentWeight,augmentMatrix]

/-- The actual squared Frobenius loss, expressed in Choi input coordinates. -/
def parentChoiLoss (ψ : StateVector 11 3) (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) : ℝ :=
  basisBlockLoss (leftMarginal (tripartiteState ψ B i hi)) U

/-- The exact factor 81 connects the physical support loss and the Gram loss. -/
theorem parentChoiLoss_eq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    parentChoiLoss ψ B i hi U = 81*parentCartanLoss hψ B i hi U := by
  let w := parentEigenvalue hψ B i hi
  let X := parentEigenmatrix hψ B i hi
  have hh (k : Option Idx) : (augmentMatrix X k).IsHermitian := by
    cases k with
    | none => exact Matrix.isHermitian_one
    | some k => exact parentEigenmatrix_hermitian hψ B i hi k
  have hg : (729 : ℂ) • ComplementaryChoiGram.gramMatrix
      (leftMarginal (tripartiteState ψ B i hi)) =
      weightedGram (augmentWeight w) (augmentMatrix X) := by
    rw [weightedGram_augment,parentEigenmatrix_reconstruct hψ B i hi]
    change parentGram ψ B i hi = _
    unfold centeredParentGram
    abel
  rw [parentChoiLoss,basisBlockLoss_eq _ (leftMarginal_hermitian _) _ _ hh hg,
    offDiagonalEnergy_augment]
  rfl

/-- A Cartan basis for an actual AME parent has local loss at most
`162 δ/(1−δ)`; the only hypothesis beyond AME is the numerical deficit range. -/
theorem exists_parent_dephasing_basis {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (hδ : gramDeficit ψ B i hi < 1) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
      parentChoiLoss ψ B i hi U ≤ 162*gramDeficit ψ B i hi/(1-gramDeficit ψ B i hi) := by
  obtain ⟨U,hU⟩ := exists_parent_cartan_basis hψ B i hi hδ
  refine ⟨U,?_⟩
  rw [parentChoiLoss_eq hψ]
  have h := mul_le_mul_of_nonneg_left hU (by norm_num : (0 : ℝ) ≤ 81)
  calc
    _ ≤ 81*(2*gramDeficit ψ B i hi/(1-gramDeficit ψ B i hi)) := h
    _ = _ := by ring

/-- The local loss bound is monotone in the incident Gram deficit. -/
theorem exists_parent_dephasing_basis_le {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (η : ℝ)
    (hη : η < 1) (hδ : gramDeficit ψ B i hi ≤ η) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
      parentChoiLoss ψ B i hi U ≤ 162*η/(1-η) := by
  obtain ⟨U,hU⟩ := exists_parent_dephasing_basis hψ B i hi (hδ.trans_lt hη)
  refine ⟨U,hU.trans ?_⟩
  apply (div_le_div_iff₀ (by linarith : 0 < 1-gramDeficit ψ B i hi)
    (by linarith : 0 < 1-η)).mpr
  nlinarith

end
end AME113Results.ParentChoiDephasing
