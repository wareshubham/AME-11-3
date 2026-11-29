import AME113Results.WeylSpectrum

namespace AME113Results

open OpenQuantumProblem35
open scoped Matrix InnerProductSpace

private theorem matrixAct_sub {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (φ ψ : StateVector n 3) : matrixAct A (φ-ψ) = matrixAct A φ - matrixAct A ψ := by
  apply PiLp.ext
  exact congrFun (Matrix.mulVec_sub A (φ : Config n 3 → ℂ) ψ)

private theorem matrixAct_add_matrices {n : ℕ} (A B : Matrix (Config n 3) (Config n 3) ℂ)
    (φ : StateVector n 3) : matrixAct (A+B) φ = matrixAct A φ + matrixAct B φ := by
  apply PiLp.ext
  exact congrFun (Matrix.add_mulVec A B (φ : Config n 3 → ℂ))

private theorem matrixAct_sub_matrices {n : ℕ} (A B : Matrix (Config n 3) (Config n 3) ℂ)
    (φ : StateVector n 3) : matrixAct (A-B) φ = matrixAct A φ - matrixAct B φ := by
  apply PiLp.ext
  exact congrFun (Matrix.sub_mulVec A B (φ : Config n 3 → ℂ))

/-- The squared difference between pure-state probabilities of an
orthogonal projector is bounded by the squared distance between the rays
when their inner product is real. The form with its real part also holds
for an arbitrary choice of phases. -/
theorem projector_probability_diff_sq_le {n : ℕ}
    (P : Matrix (Config n 3) (Config n 3) ℂ) (hP : Pᴴ = P) (hPP : P*P = P)
    (φ ψ : StateVector n 3) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    ((expectation φ P).re - (expectation ψ P).re)^2 ≤ 1 - (⟪φ,ψ⟫_ℂ).re^2 := by
  let R := P + P - 1
  have hRs : Rᴴ = R := by
    dsimp [R]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hP]
  have hRr : Rᴴ*R = 1 := by
    rw [hRs]
    dsimp [R]
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hPP]
    abel
  have hcross : (⟪ψ, matrixAct R φ⟫_ℂ).re = (⟪φ, matrixAct R ψ⟫_ℂ).re := by
    have h := congrArg Complex.re (matrixAct_inner_adjoint R ψ φ)
    rw [hRs] at h
    rw [← h]
    have hc := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) φ (matrixAct R ψ))
    simpa only [Complex.conj_re] using hc
  have hdiag (v : StateVector n 3) : (⟪v, matrixAct R v⟫_ℂ).re = 2*(expectation v P).re - ‖v‖^2 := by
    dsimp [R]
    rw [matrixAct_sub_matrices, matrixAct_add_matrices, matrixAct_one, inner_sub_right,
      inner_add_right, ← expectation_inner, inner_self_eq_norm_sq_to_K]
    change ((expectation v P)+(expectation v P) - (‖v‖ : ℂ)^2).re = _
    rw [Complex.sub_re, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  let z := ⟪φ+ψ, matrixAct R (φ-ψ)⟫_ℂ
  have hz : z.re = 2*((expectation φ P).re - (expectation ψ P).re) := by
    dsimp only [z]
    rw [matrixAct_sub, inner_add_left, inner_sub_right, inner_sub_right]
    simp only [Complex.add_re, Complex.sub_re, hdiag, hcross, hφ, hψ, one_pow]
    ring
  have hnorm : |z.re| ≤ ‖φ+ψ‖*‖φ-ψ‖ := by
    apply (Complex.abs_re_le_norm z).trans
    have h := norm_inner_le_norm (𝕜 := ℂ) (φ+ψ) (matrixAct R (φ-ψ))
    rwa [matrixAct_norm_of_unitary R hRr] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
  rw [sq_abs, hz, mul_pow, mul_pow, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), hφ, hψ, one_pow] at hs
  change (2 : ℝ)^2*((expectation φ P).re - (expectation ψ P).re)^2 ≤
    (1+2*(⟪φ,ψ⟫_ℂ).re+1)*(1-2*(⟪φ,ψ⟫_ℂ).re+1) at hs
  nlinarith

end AME113Results
