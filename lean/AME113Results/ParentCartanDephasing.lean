import AME113Results.ParentGramDirichlet
import AME113Results.QutritDephasingGap

/-! The quantitative Cartan plane is constructed from the actual AME Gram. -/

namespace AME113Results.ParentCartanDephasing

open QutritHermitianCoordinates QutritGramCenter QutritHermitianSpectral QutritCartanPlane
open QutritGramDirichlet ParentGramDirichlet QutritCommutatorPlane QutritDephasingGap
open ParentGramTensor ParentCommutatorGram QutritSpectralBounds Finset
open OpenQuantumProblem35 SixSiteCuts
open scoped BigOperators Matrix ComplexOrder

noncomputable section

def parentCartanLoss {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (U : Matrix.unitaryGroup (Fin 3) ℂ) : ℝ :=
  ∑ k, parentEigenvalue hψ B i hi k*offDiagonalEnergy U (parentEigenmatrix hψ B i hi k)

theorem parentCartanLoss_nonneg {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    0 ≤ parentCartanLoss hψ B i hi U := by
  apply sum_nonneg
  intro k _
  apply mul_nonneg (parentEigenvalue_nonneg hψ B i hi k)
  exact sum_nonneg (fun a _ => sum_nonneg (fun b _ => by split_ifs <;> positivity))

/-- Actual Cartan basis with loss at most `2δ/(1−δ)`, derived solely from the
AME state, the constructed Hermitian spectrum, and the exact commutator identity. -/
theorem exists_parent_cartan_basis {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (hδ : gramDeficit ψ B i hi < 1) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
      parentCartanLoss hψ B i hi U ≤ 2*gramDeficit ψ B i hi/(1-gramDeficit ψ B i hi) := by
  let R := realCenteredParentGram ψ B i hi
  have hR : R.PosSemidef := realCenteredParentGram_positive hψ B i hi
  let w := parentEigenvalue hψ B i hi
  let X := parentEigenmatrix hψ B i hi
  obtain ⟨p,q,hpq,horder,-,hlower⟩ := exists_two_leading R hR
    (realCenteredParentGram_contraction hψ B i hi) (realCenteredParentGram_trace hψ B i hi)
  have hl : 1-gramDeficit ψ B i hi ≤ w q := by
    simpa only [R, w, parentEigenvalue, realCenteredParentGram_deficit hψ B i hi] using hlower
  have hw (j : Idx) : 0 ≤ w j := parentEigenvalue_nonneg hψ B i hi j
  have hq : 0 < w q := by linarith
  have hp : 0 < w p := hq.trans_le horder
  have hX (j : Idx) : (X j).IsHermitian := parentEigenmatrix_hermitian hψ B i hi j
  have he (j : Idx) : realRepresentative (centeredParentGram ψ B i hi) *ᵥ
      (fun a => hR.isHermitian.eigenvectorBasis j a) =
      hR.isHermitian.eigenvalues j • (fun a => hR.isHermitian.eigenvectorBasis j a) :=
    hR.isHermitian.mulVec_eigenvectorBasis j
  have ht (j : Idx) (hj : w j ≠ 0) : Matrix.trace (X j) = 0 :=
    centered_eigenmatrix_trace _ (parentGram_posSemidef ψ B i hi).isHermitian
      (parentGram_fixes_identity hψ B i hi) (parentGram_preservesHermitian ψ B i hi)
      _ _ hj (he j)
  have hpp : Matrix.trace (X p*X p) = 1 := by simpa [X,parentEigenmatrix,R] using eigenMatrix_pair R hR.isHermitian p p
  have hqq : Matrix.trace (X q*X q) = 1 := by simpa [X,parentEigenmatrix,R] using eigenMatrix_pair R hR.isHermitian q q
  have hpq0 : Matrix.trace (X p*X q) = 0 := by simpa only [X,parentEigenmatrix,R,if_neg hpq] using eigenMatrix_pair R hR.isHermitian p q
  obtain ⟨a,b,hab,hdet⟩ := QutritDeterminantZero.exists_unit_circle_det_zero (X p) (X q) (hX p).eq (hX q).eq
  let Z : QMat := (a : ℂ) • X p+(b : ℂ) • X q
  have hZ : Z.IsHermitian :=
    ((hX p).smul (show IsSelfAdjoint (a : ℂ) from Complex.conj_ofReal a)).add
      ((hX q).smul (show IsSelfAdjoint (b : ℂ) from Complex.conj_ofReal b))
  have hZtrace : Matrix.trace Z = 0 := by
    simp [Z, Matrix.trace_add, Matrix.trace_smul, ht p hp.ne', ht q hq.ne']
  have hZsquare : Matrix.trace (Z*Z) = 1 := by
    simp only [Z, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, hpp, hqq, hpq0,
      Matrix.trace_mul_comm (X q) (X p), smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
    have h := congrArg Complex.ofReal hab
    simpa [Complex.ofReal_add, Complex.ofReal_pow, pow_two] using h
  let U := hZ.eigenvectorUnitary
  let C : ℝ := ∑ k, w k*commutatorEnergy Z (X k)
  have hgap : (1/2 : ℝ)*parentCartanLoss hψ B i hi U ≤ C := by
    simp only [parentCartanLoss, mul_sum]
    apply sum_le_sum
    intro k _
    have hg := mul_le_mul_of_nonneg_left (dephasing_gap Z hZ hZtrace hZsquare hdet (X k)) (hw k)
    nlinarith
  have heplane : 2*w q*C ≤ 2*gramDeficit ψ B i hi := by
    have h := weighted_plane_energy w X p q hpq hw horder a b hab
    rw [parent_weighted_commutator_identity hψ B i hi] at h
    exact h
  have hL := parentCartanLoss_nonneg hψ B i hi U
  have hm := mul_le_mul_of_nonneg_left hgap (hw q)
  have hn := mul_nonneg (sub_nonneg.mpr hl) hL
  refine ⟨U,(le_div_iff₀ (sub_pos.mpr hδ)).mpr ?_⟩
  nlinarith

end
end AME113Results.ParentCartanDephasing
