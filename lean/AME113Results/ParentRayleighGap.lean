import AME113Results.WeylSpectrum
import Mathlib.Analysis.Matrix.Order

/-! A Rayleigh bound for the actual positive spectrum and the actual kernel
projection of a finite Hermitian operator. -/

namespace AME113Results.ParentRayleighGap

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix InnerProductSpace ComplexOrder

noncomputable section

variable {n : ℕ}

def IsPositiveGap (H : Matrix (Config n 3) (Config n 3) ℂ)
    (hH : H.IsHermitian) (δ : ℝ) : Prop :=
  0 < δ ∧ (∃ i, hH.eigenvalues i = δ) ∧
    ∀ i, 0 < hH.eigenvalues i → δ ≤ hH.eigenvalues i

theorem exists_positive_gap (H : Matrix (Config n 3) (Config n 3) ℂ)
    (hH : H.PosSemidef) (hne : H ≠ 0) : ∃ δ, IsPositiveGap H hH.isHermitian δ := by
  classical
  let S := univ.filter (fun i => 0 < hH.isHermitian.eigenvalues i)
  have hS : S.Nonempty := by
    by_contra hempty
    have hz : hH.isHermitian.eigenvalues = 0 := by
      funext i
      have hn : ¬ 0 < hH.isHermitian.eigenvalues i := by
        intro hi
        exact hempty ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
      exact le_antisymm (le_of_not_gt hn) (hH.eigenvalues_nonneg i)
    exact hne (hH.isHermitian.eigenvalues_eq_zero_iff.mp hz)
  obtain ⟨i,hi,hmin⟩ := exists_min_image S hH.isHermitian.eigenvalues hS
  refine ⟨hH.isHermitian.eigenvalues i, (mem_filter.mp hi).2, ⟨i,rfl⟩, ?_⟩
  intro j hj
  exact hmin j (mem_filter.mpr ⟨mem_univ j,hj⟩)

theorem matrixAct_eigenvector (H : Matrix (Config n 3) (Config n 3) ℂ)
    (hH : H.IsHermitian) (i : Config n 3) :
    matrixAct H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  apply PiLp.ext
  intro x
  exact congrFun (hH.mulVec_eigenvectorBasis i) x

theorem eigenvector_inner_action (H : Matrix (Config n 3) (Config n 3) ℂ)
    (hH : H.IsHermitian) (i : Config n 3) (v : StateVector n 3) :
    ⟪hH.eigenvectorBasis i, matrixAct H v⟫_ℂ =
      (hH.eigenvalues i : ℂ) * ⟪hH.eigenvectorBasis i,v⟫_ℂ := by
  have h := matrixAct_inner_adjoint H (hH.eigenvectorBasis i) v
  rw [hH.eq, matrixAct_eigenvector H hH i, inner_smul_left, Complex.conj_ofReal] at h
  exact h.symm

theorem energy_eigenvalues (H : Matrix (Config n 3) (Config n 3) ℂ)
    (hH : H.IsHermitian) (v : StateVector n 3) :
    (expectation v H).re =
      ∑ i, hH.eigenvalues i * ‖⟪hH.eigenvectorBasis i,v⟫_ℂ‖^2 := by
  rw [expectation_inner, ← hH.eigenvectorBasis.sum_inner_mul_inner v (matrixAct H v),
    Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [eigenvector_inner_action H hH i v, ← inner_conj_symm]
  have hz (z : ℂ) : star z * z = ((‖z‖^2 : ℝ) : ℂ) := by
    simpa [pow_two, mul_comm] using Complex.mul_conj' z
  change (star ⟪hH.eigenvectorBasis i,v⟫_ℂ *
    ((hH.eigenvalues i : ℂ) * ⟪hH.eigenvectorBasis i,v⟫_ℂ)).re = _
  rw [mul_left_comm, hz, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem rayleigh_on_kernel_orthogonal (H : Matrix (Config n 3) (Config n 3) ℂ)
    (hH : H.PosSemidef) (δ : ℝ)
    (hδ : ∀ i, 0 < hH.isHermitian.eigenvalues i → δ ≤ hH.isHermitian.eigenvalues i)
    (v : StateVector n 3)
    (horth : ∀ i, hH.isHermitian.eigenvalues i = 0 →
      ⟪hH.isHermitian.eigenvectorBasis i,v⟫_ℂ = 0) :
    δ * ‖v‖^2 ≤ (expectation v H).re := by
  rw [← hH.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right v,
    mul_sum, energy_eigenvalues H hH.isHermitian v]
  apply sum_le_sum
  intro i _
  by_cases hz : hH.isHermitian.eigenvalues i = 0
  · rw [horth i hz]
    simp
  · exact mul_le_mul_of_nonneg_right (hδ i (lt_of_le_of_ne (hH.eigenvalues_nonneg i)
      (Ne.symm hz))) (sq_nonneg _)

theorem kernel_projection_rayleigh
    (H P : Matrix (Config n 3) (Config n 3) ℂ)
    (hH : H.PosSemidef) (hP : IsStarProjection P)
    (hker : ∀ v : Config n 3 → ℂ, P *ᵥ v = v ↔ H *ᵥ v = 0)
    (δ : ℝ)
    (hδ : ∀ i, 0 < hH.isHermitian.eigenvalues i → δ ≤ hH.isHermitian.eigenvalues i)
    (v : StateVector n 3) :
    δ * ‖v-matrixAct P v‖^2 ≤ (expectation v H).re := by
  have hPv : matrixAct H (matrixAct P v) = 0 := by
    apply PiLp.ext
    intro x
    have hfix : P *ᵥ (P *ᵥ (v : Config n 3 → ℂ)) = P *ᵥ (v : Config n 3 → ℂ) := by
      rw [Matrix.mulVec_mulVec, hP.1]
    exact congrFun ((hker _).mp hfix) x
  have hsub : matrixAct H (v-matrixAct P v) = matrixAct H v := by
    apply PiLp.ext
    intro x
    change (H *ᵥ ((v : Config n 3 → ℂ) - (P *ᵥ (v : Config n 3 → ℂ)))) x = _
    rw [Matrix.mulVec_sub]
    change matrixAct H v x - matrixAct H (matrixAct P v) x = _
    rw [hPv]
    simp
  have horth : ∀ i, hH.isHermitian.eigenvalues i = 0 →
      ⟪hH.isHermitian.eigenvectorBasis i,v-matrixAct P v⟫_ℂ = 0 := by
    intro i hi
    have hzero : H *ᵥ ⇑(hH.isHermitian.eigenvectorBasis i) = 0 := by
      rw [hH.isHermitian.mulVec_eigenvectorBasis, hi, zero_smul]
    have hfix : matrixAct P (hH.isHermitian.eigenvectorBasis i) =
        hH.isHermitian.eigenvectorBasis i := by
      apply PiLp.ext
      exact congrFun ((hker _).mpr hzero)
    have hpstar : Pᴴ = P := hP.2
    have ha := matrixAct_inner_adjoint P (hH.isHermitian.eigenvectorBasis i) v
    rw [hpstar, hfix] at ha
    rw [inner_sub_right, ← ha, sub_self]
  have henergy : expectation (v-matrixAct P v) H = expectation v H := by
    rw [expectation_inner, hsub, inner_sub_left, expectation_inner]
    have hz : ⟪matrixAct P v,matrixAct H v⟫_ℂ = 0 := by
      have h := matrixAct_inner_adjoint H (matrixAct P v) v
      rw [hH.isHermitian.eq, hPv, inner_zero_left] at h
      exact h.symm
    rw [hz, sub_zero]
  have hr := rayleigh_on_kernel_orthogonal H hH δ hδ (v-matrixAct P v) horth
  rwa [henergy] at hr

end
end AME113Results.ParentRayleighGap
