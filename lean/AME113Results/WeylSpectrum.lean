import AME113.MaxModulus
import AME113Results.WeylEigenvectors

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

private theorem trit_add_three (a : Trit) : a+a+a = 0 := by
  have h : ∀ t : Trit, t+t+t = 0 := by decide
  exact h a

/-- The ternary Weyl convention used here gives matrices of order dividing three. -/
theorem weyl_pow_three {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u : PauliLabel n) :
    weylMatrix ζ u ^ 3 = 1 := by
  rw [pow_succ, pow_two, weyl_mul hζ, smul_mul_assoc, weyl_mul hζ, ← mul_smul,
    ← ternaryCharacter_add hζ]
  have hz : u+u+u = 0 := by
    funext i
    apply Prod.ext <;> exact trit_add_three _
  have hp : weylProductPhase u u + weylProductPhase (u+u) u = 0 := by
    unfold weylProductPhase
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    simp only [Pi.add_apply, Prod.snd_add, ← add_mul, ← add_assoc, trit_add_three, zero_mul]
  rw [hp, hz, ternaryCharacter_zero, one_smul, weyl_identity]

theorem pauli_double_nonzero {n : ℕ} {u : PauliLabel n} (hu : u ≠ 0) : u+u ≠ 0 := by
  intro h
  apply hu
  funext i
  have hpair : (u i)+(u i) = 0 := congrFun h i
  have he : ∀ a : Trit × Trit, a+a = 0 → a = 0 := by decide
  exact he _ hpair

theorem pauli_double_weight {n : ℕ} (u : PauliLabel n) :
    pauliWeight (u+u) = pauliWeight u := by
  unfold pauliWeight
  apply sum_congr rfl
  intro i _
  have he : ∀ a : Trit × Trit, a+a = 0 ↔ a = 0 := by decide
  simp only [Pi.add_apply, he]

/-- Average the three powers of an order-three matrix. -/
noncomputable def cyclicAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1/3 : ℂ) • (1 + U + U^2)

theorem cyclicAverage_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U^3 = 1) :
    U * cyclicAverage U = cyclicAverage U := by
  unfold cyclicAverage
  rw [Matrix.mul_smul, mul_add, mul_add, mul_one, ← pow_two, ← pow_succ', hU]
  congr 1
  abel

/-- The order-three average is idempotent. -/
theorem cyclicAverage_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U^3 = 1) :
    cyclicAverage U * cyclicAverage U = cyclicAverage U := by
  set P := cyclicAverage U with hP
  have hf : U*P = P := cyclicAverage_fixed U hU
  have hf' : U^2*P = P := by rw [pow_two, Matrix.mul_assoc, hf, hf]
  calc
    P*P = ((1/3 : ℂ) • (1+U+U^2))*P := rfl
    _ = (1/3 : ℂ) • (P+P+P) := by rw [Matrix.smul_mul, add_mul, add_mul, one_mul, hf, hf']
    _ = P := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
      ring

/-- A unitary order-three average is self-adjoint. -/
theorem cyclicAverage_selfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U^3 = 1) (hunit : Uᴴ * U = 1) :
    (cyclicAverage U)ᴴ = cyclicAverage U := by
  have hstar : Uᴴ = U^2 := by
    calc
      Uᴴ = Uᴴ * (U*U^2) := by rw [← pow_succ', hU, mul_one]
      _ = U^2 := by rw [← Matrix.mul_assoc, hunit, one_mul]
  have hstar' : (U^2)ᴴ = U := by rw [← hstar, Matrix.conjTranspose_conjTranspose]
  unfold cyclicAverage
  simp only [Matrix.conjTranspose_smul, star_div₀, star_one, star_ofNat,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, hstar', hstar]
  congr 1
  abel

theorem expectation_add {n : ℕ} (ψ : StateVector n 3)
    (A B : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation ψ (A+B) = expectation ψ A + expectation ψ B := by
  simp only [expectation, Matrix.add_apply, mul_add, add_mul, sum_add_distrib]

/-- Every eigenvalue outcome of a nonidentity weight-at-most-five Weyl
operator has probability one third in an AME(11,3) state. -/
theorem ame_cyclicAverage_expectation {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {u : PauliLabel 11}
    (hu : u ≠ 0) (hwt : pauliWeight u ≤ 5) (phase : ℂ) :
    expectation ψ (cyclicAverage (phase • weylMatrix ζ u)) = (1/3 : ℂ) := by
  have hz := ame_weyl_expectation_zero hψ hζ hu hwt
  have hz' := ame_weyl_expectation_zero hψ hζ (pauli_double_nonzero hu) (by
    rwa [pauli_double_weight])
  have hn : expectation ψ (1 : Matrix (Config 11 3) (Config 11 3) ℂ) = 1 := by
    rw [← weyl_identity ζ, weyl_expectation_identity, AME113.sum_normSq_eq_one hψ,
      Complex.ofReal_one]
  rw [cyclicAverage, expectation_smul, expectation_add, expectation_add, hn,
    expectation_smul, hz, mul_zero, add_zero, pow_two, Matrix.smul_mul, Matrix.mul_smul,
    weyl_mul hζ.pow_eq_one, expectation_smul, expectation_smul, expectation_smul, hz']
  ring

/-- A matrix acts on the finite Hilbert space in its coefficient basis. -/
noncomputable def matrixAct {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (φ : StateVector n 3) : StateVector n 3 :=
  mkStateVector (A *ᵥ (φ : Config n 3 → ℂ))

theorem matrixAct_add {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (φ ψ : StateVector n 3) : matrixAct A (φ+ψ) = matrixAct A φ + matrixAct A ψ := by
  apply PiLp.ext
  intro i
  exact congrFun (Matrix.mulVec_add A (φ : Config n 3 → ℂ) ψ) i

theorem matrixAct_smul {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (z : ℂ) (φ : StateVector n 3) : matrixAct A (z • φ) = z • matrixAct A φ := by
  apply PiLp.ext
  intro i
  exact congrFun (Matrix.mulVec_smul A z (φ : Config n 3 → ℂ)) i

theorem matrixAct_matrix_smul {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (z : ℂ) (φ : StateVector n 3) : matrixAct (z • A) φ = z • matrixAct A φ := by
  apply PiLp.ext
  exact congrFun (Matrix.smul_mulVec z A (φ : Config n 3 → ℂ))

theorem matrixAct_one {n : ℕ} (φ : StateVector n 3) : matrixAct 1 φ = φ := by
  apply PiLp.ext
  exact congrFun (Matrix.one_mulVec (φ : Config n 3 → ℂ))

theorem matrixAct_zero_vector {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ) :
    matrixAct A 0 = 0 := by
  apply PiLp.ext
  exact congrFun (Matrix.mulVec_zero A)

theorem expectation_inner {n : ℕ} (φ : StateVector n 3)
    (A : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation φ A = ⟪φ, matrixAct A φ⟫_ℂ := by
  rw [PiLp.inner_apply]
  simp only [expectation, RCLike.inner_apply', matrixAct, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, mul_sum, mul_assoc]
  rfl

theorem matrixAct_inner_adjoint {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (φ ψ : StateVector n 3) :
    ⟪matrixAct A φ, ψ⟫_ℂ = ⟪φ, matrixAct Aᴴ ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', matrixAct, Matrix.mulVec,
    dotProduct, map_sum, map_mul, mul_sum, sum_mul, Matrix.conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (star (A j i) * star (φ i)) * ψ j = star (φ i) * (star (A j i) * ψ j)
  ring

theorem matrixAct_mul {n : ℕ} (A B : Matrix (Config n 3) (Config n 3) ℂ)
    (φ : StateVector n 3) : matrixAct A (matrixAct B φ) = matrixAct (A*B) φ := by
  unfold matrixAct
  rw [← Matrix.mulVec_mulVec]

theorem matrixAct_inner_of_unitary {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (hA : Aᴴ*A = 1) (φ ψ : StateVector n 3) :
    ⟪matrixAct A φ, matrixAct A ψ⟫_ℂ = ⟪φ,ψ⟫_ℂ := by
  rw [matrixAct_inner_adjoint, matrixAct_mul, hA, matrixAct_one]

theorem matrixAct_norm_of_unitary {n : ℕ} (A : Matrix (Config n 3) (Config n 3) ℂ)
    (hA : Aᴴ * A = 1) (φ : StateVector n 3) : ‖matrixAct A φ‖ = ‖φ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), matrixAct_inner_adjoint, matrixAct_mul, hA,
    matrixAct_one, ← norm_sq_eq_re_inner]

theorem weyl_expectation_norm_le {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (φ : StateVector n 3) :
    ‖expectation φ (weylMatrix ζ u)‖ ≤ ‖φ‖^2 := by
  rw [expectation_inner, pow_two]
  simpa only [matrixAct_norm_of_unitary _ (weyl_conjTranspose_mul_self hζ u)] using
    norm_inner_le_norm (𝕜 := ℂ) φ (matrixAct (weylMatrix ζ u) φ)

theorem cyclicAverage_preserves_fixed {n : ℕ} (U : Matrix (Config n 3) (Config n 3) ℂ)
    (φ : StateVector n 3) (h : U *ᵥ (φ : Config n 3 → ℂ) = φ) : matrixAct (cyclicAverage U) φ = φ := by
  classical
  apply PiLp.ext
  intro i
  change ((cyclicAverage U) *ᵥ (φ : Config n 3 → ℂ)) i = φ i
  rw [cyclicAverage, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, pow_two, ← Matrix.mulVec_mulVec, h, h]
  change (1/3 : ℂ) * (φ i + φ i + φ i) = φ i
  ring

theorem weyl_eigenvalue_cube_one {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (φ : StateVector n 3) (hφ : ‖φ‖ = 1) {z : ℂ}
    (he : weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = z • (φ : Config n 3 → ℂ)) : z^3 = 1 := by
  classical
  have hp (k : ℕ) : weylMatrix ζ u ^ k *ᵥ (φ : Config n 3 → ℂ) =
      z^k • (φ : Config n 3 → ℂ) := by
    induction k with
    | zero => simp [Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ' (weylMatrix ζ u), ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, he,
        smul_smul, pow_succ]
  have hs := hp 3
  rw [weyl_pow_three hζ, Matrix.one_mulVec] at hs
  have hn : (φ : Config n 3 → ℂ) ≠ 0 := by
    intro ht
    have ht' : φ = 0 := PiLp.ext (congrFun ht)
    rw [ht', norm_zero] at hφ
    norm_num at hφ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have h := congrFun hs i
  change φ i = z^3 * φ i at h
  exact mul_right_cancel₀ hi (h.symm.trans (one_mul _).symm)

theorem phased_weyl_data {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) {A : StateVector n 3} (hA : ‖A‖ = 1) {z : ℂ}
    (he : weylMatrix ζ u *ᵥ (A : Config n 3 → ℂ) = z • (A : Config n 3 → ℂ)) :
    let U := z⁻¹ • weylMatrix ζ u
    U^3 = 1 ∧ Uᴴ*U = 1 ∧ matrixAct U A = A := by
  dsimp only
  let U := z⁻¹ • weylMatrix ζ u
  have hz := weyl_eigenvalue_cube_one hζ u A hA he
  have hzn : z ≠ 0 := by intro h; simp [h] at hz
  have hi : (z⁻¹)^3 = 1 := by rw [inv_pow, hz, inv_one]
  have hn := Complex.norm_eq_one_of_pow_eq_one hi (by decide)
  have hunit : star (z⁻¹) * z⁻¹ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hn]
    norm_num
  refine ⟨?_,?_,?_⟩
  · rw [smul_pow, hi, weyl_pow_three hζ, one_smul]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hunit,
      weyl_conjTranspose_mul_self hζ, one_smul]
  · apply PiLp.ext
    intro i
    change ((z⁻¹ • weylMatrix ζ u) *ᵥ (A : Config n 3 → ℂ)) i = A i
    rw [Matrix.smul_mulVec, he, smul_smul, inv_mul_cancel₀ hzn, one_smul]

private theorem weyl_eigenvector_overlap_le_outcome {n : ℕ} (ψ φ : StateVector n 3)
    (hφ : ‖φ‖ = 1) {ζ : ℂ} (hζ : ζ^3 = 1) (u : PauliLabel n) {z : ℂ}
    (he : weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = z • (φ : Config n 3 → ℂ)) :
    ‖⟪φ,ψ⟫_ℂ‖^2 ≤ (expectation ψ (cyclicAverage (z⁻¹ • weylMatrix ζ u))).re := by
  classical
  let a := z⁻¹
  let U := a • weylMatrix ζ u
  obtain ⟨hU3,hUunit,hUfix⟩ := phased_weyl_data hζ u hφ he
  have hUfix' : U *ᵥ (φ : Config n 3 → ℂ) = φ :=
    congrArg (fun x : StateVector n 3 => (x : Config n 3 → ℂ)) hUfix
  let P := cyclicAverage U
  have hPfix : matrixAct P φ = φ := cyclicAverage_preserves_fixed U φ hUfix'
  have hPstar : Pᴴ = P := cyclicAverage_selfAdjoint U hU3 hUunit
  have hPP : P*P = P := cyclicAverage_idempotent U hU3
  have hn : ‖matrixAct P ψ‖^2 = (expectation ψ P).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), matrixAct_inner_adjoint, hPstar, matrixAct_mul, hPP,
      ← expectation_inner]
    rfl
  have hinner : ⟪φ, ψ⟫_ℂ = ⟪φ, matrixAct P ψ⟫_ℂ := by
    nth_rw 1 [← hPfix]
    rw [matrixAct_inner_adjoint, hPstar]
  have hl := norm_inner_le_norm (𝕜 := ℂ) φ (matrixAct P ψ)
  rw [hφ, one_mul] at hl
  rw [hinner, ← hn]
  exact pow_le_pow_left₀ (norm_nonneg _) hl 2

/-- An AME state has squared overlap at most one third with any unit
eigenvector of a nonidentity physical Weyl operator of weight at most five. -/
theorem ame_low_weight_eigenvector_overlap_le {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {u : PauliLabel 11} (hu : u ≠ 0)
    (hw : pauliWeight u ≤ 5) (φ : StateVector 11 3) (hφ : ‖φ‖ = 1) {z : ℂ}
    (he : weylMatrix ζ u *ᵥ (φ : Config 11 3 → ℂ) = z • (φ : Config 11 3 → ℂ)) :
    ‖⟪φ,ψ⟫_ℂ‖^2 ≤ 1/3 := by
  have h := weyl_eigenvector_overlap_le_outcome ψ φ hφ hζ.pow_eq_one u he
  rw [ame_cyclicAverage_expectation hψ hζ hu hw] at h
  simpa using h

/-- Danielsen's distance bound gives the one-stabilizer overlap bound. -/
theorem ame_stabilizer_overlap_le_third (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (L : Submodule Trit (PauliLabel 11)) (hdim : Module.finrank Trit L = 11)
    (hL : IsIsotropic L) (φ : StateVector 11 3) (hφ : ‖φ‖ = 1)
    (he : ∀ u ∈ L, ∃ z : ℂ,
      weylMatrix ζ u *ᵥ (φ : Config 11 3 → ℂ) = z • (φ : Config 11 3 → ℂ)) :
    ‖⟪φ,ψ⟫_ℂ‖^2 ≤ 1/3 := by
  obtain ⟨u, hum, hu, hw⟩ := hD L hdim hL
  obtain ⟨_, hr⟩ := he u hum
  exact ame_low_weight_eigenvector_overlap_le hψ hζ hu hw φ hφ hr

end AME113Results
