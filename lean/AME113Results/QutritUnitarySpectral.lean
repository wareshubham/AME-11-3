import AME113Results.QutritTopRay
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Actual unitary diagonalization of a qutrit matrix

The real and imaginary Hermitian parts commute. Their joint eigenspaces
give an orthonormal basis, so the diagonalization is derived for every
unitary matrix, including the local commutators used in NC-06.
-/

namespace AME113Results.QutritUnitarySpectral

open Finset Module.End
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

abbrev QMat := Matrix (Fin 3) (Fin 3) ℂ
abbrev QVec := EuclideanSpace ℂ (Fin 3)

theorem exists_joint_eigenbasis (A B : Module.End ℂ QVec)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAB : Commute A B) :
    ∃ (b : OrthonormalBasis (Fin 3) ℂ QVec) (a c : Fin 3 → ℂ),
      (∀ i, A (b i) = a i • b i) ∧ ∀ i, B (b i) = c i • b i := by
  classical
  let J := Eigenvalues B × Eigenvalues A
  let V : J → Submodule ℂ QVec := fun j => eigenspace A j.2 ⊓ eigenspace B j.1
  let : ∀ j : J, NormedAddCommGroup (V j) := fun j => inferInstance
  let : ∀ j : J, InnerProductSpace ℂ (V j) := fun j => inferInstance
  have hjinj : Function.Injective (fun j : J => ((j.1 : ℂ), (j.2 : ℂ))) := by
    intro i j h
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · exact Subtype.ext (congrArg Prod.snd h)
  have horth : OrthogonalFamily ℂ (fun j => (V j : Type)) (fun j => (V j).subtypeₗᵢ) := by
    intro i j hij v w
    have hij' : ((i.1 : ℂ),(i.2 : ℂ)) ≠ ((j.1 : ℂ),(j.2 : ℂ)) := hjinj.ne hij
    exact (hA.orthogonalFamily_eigenspace_inf_eigenspace hB) hij' v w
  have htop : (⨆ j : J, V j) = ⊤ := by
    apply top_unique
    rw [← hA.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hB hAB]
    apply iSup_le
    intro α
    apply iSup_le
    intro β
    by_cases hα : HasEigenvalue A α
    · by_cases hβ : HasEigenvalue B β
      · exact le_iSup_of_le (⟨β,hβ⟩,⟨α,hα⟩) le_rfl
      · have hz : eigenspace B β = ⊥ := not_ne_iff.mp hβ
        simp only [hz, inf_bot_eq, bot_le]
    · have hz : eigenspace A α = ⊥ := not_ne_iff.mp hα
      simp only [hz, bot_inf_eq, bot_le]
  have hint : DirectSum.IsInternal V := horth.isInternal_iff.mpr (by simp [htop])
  have hdim : Module.finrank ℂ QVec = 3 := by simp [QVec]
  let b := hint.subordinateOrthonormalBasis hdim horth
  let idx (i : Fin 3) : J := hint.subordinateOrthonormalBasisIndex hdim i horth
  have hmem (i : Fin 3) : b i ∈ V (idx i) :=
    hint.subordinateOrthonormalBasis_subordinate hdim i horth
  refine ⟨b,fun i => (idx i).2,fun i => (idx i).1,?_,?_⟩
  · intro i
    exact mem_eigenspace_iff.mp (hmem i).1
  · intro i
    exact mem_eigenspace_iff.mp (hmem i).2

theorem exists_eigenbasis (L : Matrix.unitaryGroup (Fin 3) ℂ) :
    ∃ (b : OrthonormalBasis (Fin 3) ℂ QVec) (d : Fin 3 → ℂ),
      (∀ i, Matrix.toEuclideanLin (L : QMat) (b i) = d i • b i) ∧
      ∀ i, ‖d i‖ = 1 := by
  classical
  let R : QMat := realPart (L : QMat)
  let S : QMat := imaginaryPart (L : QMat)
  let A : Module.End ℂ QVec := Matrix.toEuclideanLin R
  let B : Module.End ℂ QVec := Matrix.toEuclideanLin S
  have hR : R.IsHermitian := (realPart (L : QMat)).property.isHermitian
  have hS : S.IsHermitian := (imaginaryPart (L : QMat)).property.isHermitian
  have hA : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hR
  have hB : B.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  have hRS : Commute R S :=
    isStarNormal_iff_commute_realPart_imaginaryPart.mp inferInstance
  have hAB : Commute A B := hRS.map (Matrix.toLpLinAlgEquiv 2)
  obtain ⟨b,a,c,ha,hc⟩ := exists_joint_eigenbasis A B hA hB hAB
  let d (i : Fin 3) : ℂ := a i + Complex.I * c i
  have hdecomp : Matrix.toEuclideanLin (L : QMat) = A + Complex.I • B := by
    have h := realPart_add_I_smul_imaginaryPart (L : QMat)
    have hm := congrArg (fun M : QMat => Matrix.toEuclideanLin M) h
    simpa only [map_add, map_smul] using hm.symm
  have he (i : Fin 3) : Matrix.toEuclideanLin (L : QMat) (b i) = d i • b i := by
    rw [hdecomp, LinearMap.add_apply, LinearMap.smul_apply, ha, hc, smul_smul,
      ← add_smul]
  refine ⟨b,d,he,fun i => ?_⟩
  have hn := ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)) L.property) (b i)
  change ‖Matrix.toEuclideanLin (L : QMat) (b i)‖ = ‖b i‖ at hn
  simpa only [he i, norm_smul, b.norm_eq_one, mul_one] using hn

theorem exists_unitary_diagonalization (L : Matrix.unitaryGroup (Fin 3) ℂ) :
    ∃ (U : Matrix.unitaryGroup (Fin 3) ℂ) (d : Fin 3 → ℂ),
      (L : QMat) = (U : QMat) * Matrix.diagonal d * (U : QMat)ᴴ ∧
      ∀ i, ‖d i‖ = 1 := by
  classical
  obtain ⟨b,d,he,hd⟩ := exists_eigenbasis L
  let U : Matrix.unitaryGroup (Fin 3) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin 3) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  have hcol (j : Fin 3) : (L : QMat) *ᵥ (fun i => b j i) = d j • (fun i => b j i) := by
    exact congrArg (fun v : QVec => fun i => v i) (he j)
  have hLU : (L : QMat) * (U : QMat) = (U : QMat) * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    change ((L : QMat) *ᵥ (fun k => b j k)) i = b j i * d j
    exact (congrFun (hcol j) i).trans (mul_comm _ _)
  refine ⟨U,d,?_,hd⟩
  calc
    (L : QMat) = (L : QMat) * ((U : QMat) * (U : QMat)ᴴ) := by
      have hU : (U : QMat) * (U : QMat)ᴴ = 1 := Unitary.coe_mul_star_self U
      rw [hU, mul_one]
    _ = ((L : QMat) * (U : QMat)) * (U : QMat)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = _ := by rw [hLU]

theorem diagonal_conjugate_difference (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (d : Fin 3 → ℂ) (z : ℂ) :
    (U : QMat) * Matrix.diagonal d * (U : QMat)ᴴ - z • (1 : QMat) =
      (U : QMat) * Matrix.diagonal (fun i => d i-z) * (U : QMat)ᴴ := by
  let F := Unitary.conjStarAlgAut ℂ QMat U
  have hh : F (Matrix.diagonal d - z • (1 : QMat)) = F (Matrix.diagonal d) - z • 1 := by
    rw [map_sub, map_smul, map_one]
  have hd : Matrix.diagonal d - z • (1 : QMat) = Matrix.diagonal (fun i => d i-z) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hd] at hh
  exact hh.symm

theorem diagonal_conjugate_trace_square (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (d : Fin 3 → ℂ) :
    (Matrix.trace (((U : QMat) * Matrix.diagonal d * (U : QMat)ᴴ)ᴴ *
      ((U : QMat) * Matrix.diagonal d * (U : QMat)ᴴ))).re = ∑ i, ‖d i‖^2 := by
  let F := Unitary.conjStarAlgAut ℂ QMat U
  have hm : ((U : QMat) * Matrix.diagonal d * (U : QMat)ᴴ)ᴴ *
      ((U : QMat) * Matrix.diagonal d * (U : QMat)ᴴ) =
        F ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) := by
    rw [map_mul]
    change star (F (Matrix.diagonal d)) * F (Matrix.diagonal d) =
      F (star (Matrix.diagonal d)) * F (Matrix.diagonal d)
    rw [map_star]
  rw [hm]
  change (Matrix.trace ((U : QMat) * ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) *
    (U : QMat)ᴴ)).re = _
  rw [QutritTopRay.trace_unitary_conjugate, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  change (starRingEnd ℂ (d i) * d i).re = ‖d i‖^2
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem determinant_diagonal_conjugate (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (d : Fin 3 → ℂ) :
    Matrix.det ((U : QMat) * Matrix.diagonal d * (U : QMat)ᴴ) = ∏ i, d i := by
  have hu : Matrix.det (U : QMat) * Matrix.det (U : QMat)ᴴ = 1 := by
    have hU : (U : QMat) * (U : QMat)ᴴ = 1 := Unitary.coe_mul_star_self U
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_assoc, mul_comm (Matrix.det (Matrix.diagonal d)),
    ← mul_assoc, hu, one_mul, Matrix.det_diagonal]

end
end AME113Results.QutritUnitarySpectral
