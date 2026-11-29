import AME113Results.Observables

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

private theorem expectation_dotProduct {n : ℕ} (ψ : StateVector n 3)
    (A : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation ψ A = (star (ψ : Config n 3 → ℂ)) ⬝ᵥ (A *ᵥ (ψ : Config n 3 → ℂ)) := by
  simp only [expectation, dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum, mul_assoc]

private theorem expectation_mul_right_eigen {n : ℕ} (ψ : StateVector n 3)
    (A B : Matrix (Config n 3) (Config n 3) ℂ) {eigenvalue : ℂ}
    (h : B *ᵥ (ψ : Config n 3 → ℂ) = eigenvalue • (ψ : Config n 3 → ℂ)) :
    expectation ψ (A*B) = eigenvalue * expectation ψ A := by
  rw [expectation_dotProduct, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, dotProduct_smul,
    expectation_dotProduct, smul_eq_mul]

private theorem weyl_eigenvector_facts {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (ψ : StateVector n 3) (hψ : ∑ x : Config n 3, ‖ψ x‖^2 = 1)
    (w : PauliLabel n) {eigenvalue : ℂ}
    (h : weylMatrix ζ w *ᵥ (ψ : Config n 3 → ℂ) = eigenvalue • (ψ : Config n 3 → ℂ)) :
    ‖eigenvalue‖ = 1 ∧
    ∀ A : Matrix (Config n 3) (Config n 3) ℂ,
      expectation ψ (weylMatrix ζ w * A) = eigenvalue * expectation ψ A := by
  let W := weylMatrix ζ w
  let v : Config n 3 → ℂ := ψ
  have hn : v ≠ 0 := by
    intro hz
    have hzero (x : Config n 3) : ψ x = 0 := congrFun hz x
    simp [hzero] at hψ
  have hunit : W.conjTranspose * W = 1 := weyl_conjTranspose_mul_self hζ w
  have hs : eigenvalue • (W.conjTranspose *ᵥ v) = v := by
    have hh := congrArg (fun M : Matrix (Config n 3) (Config n 3) ℂ => M *ᵥ v) hunit
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, Matrix.one_mulVec] at hh
    exact hh
  have hl : eigenvalue ≠ 0 := by
    intro hz
    apply hn
    simpa [hz] using hs.symm
  have ha : W.conjTranspose *ᵥ v = eigenvalue⁻¹ • v := by
    have hh := congrArg (fun v' : Config n 3 → ℂ => eigenvalue⁻¹ • v') hs
    simpa only [smul_smul, inv_mul_cancel₀ hl, one_smul] using hh
  have h₁ : expectation ψ (1 : Matrix (Config n 3) (Config n 3) ℂ) = 1 := by
    rw [← weyl_identity ζ, weyl_expectation_identity, hψ, Complex.ofReal_one]
  have heigenvalue : expectation ψ W = eigenvalue := by
    have he := expectation_mul_right_eigen ψ 1 W h
    rwa [one_mul, h₁, mul_one] at he
  have heigenvalue' : expectation ψ W.conjTranspose = eigenvalue⁻¹ := by
    have he := expectation_mul_right_eigen ψ 1 W.conjTranspose ha
    rwa [one_mul, h₁, mul_one] at he
  have hconj : star eigenvalue = eigenvalue⁻¹ := by
    calc
      _ = star (expectation ψ W) := congrArg star heigenvalue.symm
      _ = expectation ψ W.conjTranspose := (expectation_adjoint ψ W).symm
      _ = _ := heigenvalue'
  have hnorm : ‖eigenvalue‖ = 1 := by
    have hmul : eigenvalue * star eigenvalue = 1 := by rw [hconj, mul_inv_cancel₀ hl]
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at hmul
    have hn2 : ‖eigenvalue‖^2 = 1 := Complex.ofReal_injective (hmul.trans Complex.ofReal_one.symm)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn2)
  refine ⟨hnorm, fun A => ?_⟩
  have he := expectation_adjoint ψ (W * A)
  rw [Matrix.conjTranspose_mul, expectation_mul_right_eigen ψ _ _ ha,
    expectation_adjoint] at he
  have hh := congrArg star he
  simpa only [W, star_mul, star_star, ← hconj, mul_comm] using hh.symm

/-- In an eigenstate of a Weyl label, noncommuting labels have zero expectation. -/
theorem weyl_noncommuting_expectation_zero {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector n 3) (hψ : ∑ x : Config n 3, ‖ψ x‖^2 = 1)
    (u w : PauliLabel n) {eigenvalue : ℂ}
    (he : weylMatrix ζ w *ᵥ (ψ : Config n 3 → ℂ) = eigenvalue • (ψ : Config n 3 → ℂ))
    (hcomm : commutation u w ≠ 0) :
    expectation ψ (weylMatrix ζ u) = 0 := by
  let a := expectation ψ (weylMatrix ζ u)
  let z := ternaryCharacter ζ (-commutation u w)
  have ⟨heigenvalue, hl⟩ := weyl_eigenvector_facts hζ.pow_eq_one ψ hψ w he
  have hnonzero : eigenvalue ≠ 0 := by intro hz; simp [hz] at heigenvalue
  have hz : z ≠ 1 := by
    intro h
    have hre := ternaryCharacter_re hζ (-commutation u w)
    change z.re = _ at hre
    rw [h, if_neg (neg_ne_zero.mpr hcomm)] at hre
    norm_num at hre
  have hh := congrArg (expectation ψ) (weyl_commutation hζ.pow_eq_one u w)
  rw [expectation_mul_right_eigen ψ _ _ he, expectation_smul, hl] at hh
  change eigenvalue * a = z * (eigenvalue * a) at hh
  have hmul : (z-1) * (eigenvalue * a) = 0 := by linear_combination -hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz)))
    |>.resolve_left hnonzero

/-- The modulus of a Weyl expectation is constant upon adding an eigenlabel. -/
theorem weyl_expectation_norm_add_eigenlabel {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (ψ : StateVector n 3) (hψ : ∑ x : Config n 3, ‖ψ x‖^2 = 1)
    (u w : PauliLabel n) {eigenvalue : ℂ}
    (he : weylMatrix ζ w *ᵥ (ψ : Config n 3 → ℂ) = eigenvalue • (ψ : Config n 3 → ℂ)) :
    ‖expectation ψ (weylMatrix ζ (u+w))‖ = ‖expectation ψ (weylMatrix ζ u)‖ := by
  obtain ⟨hl, _⟩ := weyl_eigenvector_facts hζ ψ hψ w he
  have hh := congrArg (fun M => ‖expectation ψ M‖) (weyl_mul hζ u w)
  rw [expectation_mul_right_eigen ψ _ _ he, expectation_smul, norm_mul, norm_mul,
    ternaryCharacter_norm hζ, hl, one_mul, one_mul] at hh
  exact hh.symm

end AME113Results
