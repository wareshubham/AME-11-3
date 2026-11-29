import AME113Results.WeylParseval

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

/-- Coefficient matrix of the outer product of a pure state. -/
noncomputable def density {n : ℕ} (ψ : StateVector n 3) :
    Matrix (Config n 3) (Config n 3) ℂ := Matrix.vecMulVec (ψ : Config n 3 → ℂ) (star ψ)

theorem density_adjoint {n : ℕ} (ψ : StateVector n 3) :
    (density ψ).conjTranspose = density ψ := by
  ext i j
  change star (ψ j * star (ψ i)) = ψ i * star (ψ j)
  rw [star_mul, star_star]

private theorem trace_density_conjugate {n : ℕ} (ψ : StateVector n 3)
    (U : Matrix (Config n 3) (Config n 3) ℂ) :
    Matrix.trace ((density ψ).conjTranspose * (U * density ψ * U.conjTranspose)) =
      (‖expectation ψ U‖ : ℂ)^2 := by
  rw [density_adjoint]
  unfold density
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul (U *ᵥ (ψ : Config n 3 → ℂ)),
    Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_smul]
  have hleft : (star (ψ : Config n 3 → ℂ)) ⬝ᵥ (U *ᵥ (ψ : Config n 3 → ℂ)) =
      expectation ψ U := by
    simp only [expectation, dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum, mul_assoc]
  rw [hleft]
  change expectation ψ U *
    ((ψ : Config n 3 → ℂ) ⬝ᵥ ((star (ψ : Config n 3 → ℂ)) ᵥ* U.conjTranspose)) = _
  have hright : (ψ : Config n 3 → ℂ) ⬝ᵥ
      ((star (ψ : Config n 3 → ℂ)) ᵥ* U.conjTranspose) = star (expectation ψ U) := by
    simp only [expectation, dotProduct, Matrix.vecMul, Matrix.conjTranspose_apply,
      Pi.star_apply, mul_sum, star_sum, star_mul, star_star]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hright, Complex.star_def, Complex.mul_conj']

private theorem trace_conjugate_coefficient {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (A : Matrix (Config n 3) (Config n 3) ℂ) (u v : PauliLabel n) :
    Matrix.trace ((weylMatrix ζ u).conjTranspose *
      (weylMatrix ζ v * A * (weylMatrix ζ v).conjTranspose)) =
    ternaryCharacter ζ (commutation u v) *
      Matrix.trace ((weylMatrix ζ u).conjTranspose * A) := by
  let X := (weylMatrix ζ u).conjTranspose
  let Y := weylMatrix ζ v
  change Matrix.trace (X * (Y * A * Y.conjTranspose)) = _
  calc
    _ = Matrix.trace ((Y.conjTranspose * (X * Y)) * A) := by
      rw [← Matrix.mul_assoc X (Y*A), ← Matrix.mul_assoc X Y,
        Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = _ := by
      have hc : X * Y = ternaryCharacter ζ (commutation u v) • (Y * X) :=
        weyl_adjoint_commutation hζ u v
      have hu : Y.conjTranspose * Y = 1 := weyl_conjTranspose_mul_self hζ v
      rw [hc, mul_smul_comm, ← Matrix.mul_assoc _ Y X, hu, one_mul, smul_mul_assoc,
        Matrix.trace_smul]
      rfl

private theorem trace_density_coefficient {n : ℕ} (ψ : StateVector n 3)
    (U : Matrix (Config n 3) (Config n 3) ℂ) :
    Matrix.trace (U.conjTranspose * density ψ) = star (expectation ψ U) := by
  simp only [density, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, expectation,
    dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change star (U i j) * ψ i * star (ψ j) = _
  ring

theorem star_dotProduct_eq_state_inner {n : ℕ} (a b : StateVector n 3) :
    (star (a : Config n 3 → ℂ)) ⬝ᵥ (b : Config n 3 → ℂ) = ⟪a,b⟫_ℂ := by
  simp only [PiLp.inner_apply, dotProduct, Pi.star_apply, RCLike.inner_apply']
  rfl

/-- Hilbert–Schmidt Parseval for the cross term between two pure states. -/
theorem weyl_cross_expectation_parseval {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (φ ψ : StateVector n 3) :
    (∑ u : PauliLabel n, expectation φ (weylMatrix ζ u) * star (expectation ψ (weylMatrix ζ u))) =
      (Fintype.card (Config n 3) : ℂ) * (‖⟪φ,ψ⟫_ℂ‖ : ℂ)^2 := by
  have h := weyl_cross_parseval hζ (density φ) (density ψ)
  simp only [trace_density_coefficient, star_star, density_adjoint] at h
  rw [h]
  congr 1
  rw [density, density, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul]
  rw [star_dotProduct_eq_state_inner]
  have hs : (φ : Config n 3 → ℂ) ⬝ᵥ (star (ψ : Config n 3 → ℂ)) = star ⟪φ,ψ⟫_ℂ := by
    change _ = (starRingEnd ℂ) ⟪φ,ψ⟫_ℂ
    rw [inner_conj_symm, ← star_dotProduct_eq_state_inner]
    exact dotProduct_comm _ _
  rw [hs, smul_eq_mul, Complex.star_def, Complex.mul_conj']

/-- Dephasing identity for a normalized pure qutrit state. The sum counts
every commuting label, including the identity and both signs of each direction. -/
theorem weyl_commuting_expectation_sum {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector n 3) (hψ : ∑ x : Config n 3, ‖ψ x‖^2 = 1)
    (v : PauliLabel n) :
    3 * (∑ u : PauliLabel n with commutation u v = 0,
      ‖expectation ψ (weylMatrix ζ u)‖^2) =
      (Fintype.card (Config n 3) : ℝ) * (1 + 2 * ‖expectation ψ (weylMatrix ζ v)‖^2) := by
  classical
  let p (u : PauliLabel n) := ‖expectation ψ (weylMatrix ζ u)‖^2
  let d : ℝ := Fintype.card (Config n 3)
  let A := density ψ
  let Y := weylMatrix ζ v
  have he (u : PauliLabel n) :
      star (Matrix.trace ((weylMatrix ζ u).conjTranspose * A)) *
        Matrix.trace ((weylMatrix ζ u).conjTranspose * (Y * A * Y.conjTranspose)) =
        ternaryCharacter ζ (commutation u v) * (p u : ℂ) := by
    rw [trace_conjugate_coefficient hζ.pow_eq_one A u v]
    change star (Matrix.trace ((weylMatrix ζ u).conjTranspose * density ψ)) * _ = _
    simp only [A, trace_density_coefficient, star_star]
    rw [← mul_left_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hx := weyl_cross_parseval hζ A (Y * A * Y.conjTranspose)
  simp only [he] at hx
  change _ = _ * Matrix.trace ((density ψ).conjTranspose *
    (Y * density ψ * Y.conjTranspose)) at hx
  rw [trace_density_conjugate] at hx
  have hre := congrArg Complex.reAddGroupHom hx
  rw [map_sum] at hre
  have hexp : (∑ u : PauliLabel n, (if commutation u v = 0 then (1 : ℝ) else -1/2) * p u)
      = d * p v := by
    simp only [Complex.coe_reAddGroupHom, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero,
      sub_zero, ← Complex.ofReal_pow, ternaryCharacter_re hζ] at hre
    exact hre
  have hsplit :
      (∑ u : PauliLabel n, (if commutation u v = 0 then (1 : ℝ) else -1/2) * p u) =
      (3/2) * (∑ u : PauliLabel n with commutation u v = 0, p u) -
        (1/2) * ∑ u : PauliLabel n, p u := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    split_ifs <;> ring
  have htotal : ∑ u : PauliLabel n, p u = d := by
    simpa only [hψ, one_pow, mul_one] using weyl_expectation_parseval hζ ψ
  rw [hsplit, htotal] at hexp
  change 3 * (∑ u : PauliLabel n with commutation u v = 0, p u) = d * (1 + 2*p v)
  linarith

end AME113Results
