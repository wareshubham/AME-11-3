import AME113Results.Observables
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators InnerProductSpace

private noncomputable def asHilbertSchmidt {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun ij => A ij.1 ij.2

private theorem inner_asHilbertSchmidt {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    ⟪asHilbertSchmidt A, asHilbertSchmidt B⟫_ℂ = Matrix.trace (A.conjTranspose * B) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply', asHilbertSchmidt, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [sum_comm]
  rfl

private theorem sum_norm_asHilbertSchmidt {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    ‖asHilbertSchmidt A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- The Hilbert–Schmidt inner product expressed in the qutrit Weyl basis. -/
theorem weyl_cross_parseval {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (A D : Matrix (Config n 3) (Config n 3) ℂ) :
    (∑ v : PauliLabel n, star (Matrix.trace ((weylMatrix ζ v).conjTranspose * A)) *
      Matrix.trace ((weylMatrix ζ v).conjTranspose * D)) =
      (Fintype.card (Config n 3) : ℂ) * Matrix.trace (A.conjTranspose * D) := by
  classical
  let d := Fintype.card (Config n 3)
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Config n 3))
  let c : ℝ := (Real.sqrt d)⁻¹
  have hcd : c^2 * d = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  let V := EuclideanSpace ℂ (Config n 3 × Config n 3)
  let w : PauliLabel n → V := fun v => (c : ℂ) • asHilbertSchmidt (weylMatrix ζ v)
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro u v
    dsimp only [w]
    rw [inner_smul_left, inner_smul_right, inner_asHilbertSchmidt, weyl_trace_orthogonal hζ]
    by_cases h : u = v
    · rw [if_pos h, if_pos h]
      change (starRingEnd ℂ) (c : ℂ) * ((c : ℂ) * (d : ℂ)) = 1
      rw [Complex.conj_ofReal, ← mul_assoc, ← pow_two]
      exact_mod_cast hcd
    · simp [h]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    apply Eq.ge
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hw.linearIndependent]
    simpa [V, Fintype.card_prod, ZMod.card] using (mul_pow (3 : ℕ) 3 n)
  let B := OrthonormalBasis.mk hw hspan
  have he (M : Matrix (Config n 3) (Config n 3) ℂ) (v : PauliLabel n) :
      ⟪B v, asHilbertSchmidt M⟫_ℂ =
        (c : ℂ) * Matrix.trace ((weylMatrix ζ v).conjTranspose * M) := by
    change ⟪OrthonormalBasis.mk hw hspan v, asHilbertSchmidt M⟫_ℂ = _
    rw [congrFun (OrthonormalBasis.coe_mk hw hspan) v]
    dsimp only [w]
    rw [inner_smul_left, inner_asHilbertSchmidt]
    change (starRingEnd ℂ) (c : ℂ) * _ = _
    rw [Complex.conj_ofReal]
  have hstar : star (c : ℂ) = c := Complex.conj_ofReal c
  have hx := B.sum_inner_mul_inner (asHilbertSchmidt A) (asHilbertSchmidt D)
  have he' (v : PauliLabel n) :
      ⟪asHilbertSchmidt A, B v⟫_ℂ =
        (c : ℂ) * star (Matrix.trace ((weylMatrix ζ v).conjTranspose * A)) := by
    rw [← inner_conj_symm, he]
    change star ((c : ℂ) * _) = _
    rw [star_mul, hstar, mul_comm]
  simp only [he', he] at hx
  rw [inner_asHilbertSchmidt A D] at hx
  have hs (v : PauliLabel n) :
      (c : ℂ) * star (Matrix.trace ((weylMatrix ζ v).conjTranspose * A)) *
        ((c : ℂ) * Matrix.trace ((weylMatrix ζ v).conjTranspose * D)) =
      (c : ℂ)^2 * (star (Matrix.trace ((weylMatrix ζ v).conjTranspose * A)) *
        Matrix.trace ((weylMatrix ζ v).conjTranspose * D)) := by ring
  simp_rw [hs, ← mul_sum] at hx
  have hcdC : (c : ℂ)^2 * (d : ℂ) = 1 := by exact_mod_cast hcd
  change _ = (d : ℂ) * _
  rw [← hx, ← mul_assoc, mul_comm (d : ℂ), hcdC, one_mul]

/-- Finite Hilbert–Schmidt Parseval for qutrit Weyl operators. -/
theorem weyl_parseval {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (A : Matrix (Config n 3) (Config n 3) ℂ) :
    (∑ v : PauliLabel n, ‖Matrix.trace ((weylMatrix ζ v).conjTranspose * A)‖^2) =
      (Fintype.card (Config n 3) : ℝ) * ∑ i, ∑ j, ‖A i j‖^2 := by
  have h := weyl_cross_parseval hζ A A
  have hz (z : ℂ) : star z * z = (‖z‖ : ℂ)^2 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  simp_rw [hz, ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
  have he : ⟪asHilbertSchmidt A, asHilbertSchmidt A⟫_ℂ =
      (Complex.ofReal ‖asHilbertSchmidt A‖)^2 := inner_self_eq_norm_sq_to_K _
  rw [← inner_asHilbertSchmidt, he, ← Complex.ofReal_pow, sum_norm_asHilbertSchmidt,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Parseval evaluated on the density matrix of a state vector. -/
theorem weyl_expectation_parseval {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector n 3) :
    (∑ v : PauliLabel n, ‖expectation ψ (weylMatrix ζ v)‖^2) =
      (Fintype.card (Config n 3) : ℝ) * (∑ x : Config n 3, ‖ψ x‖^2)^2 := by
  let A : Matrix (Config n 3) (Config n 3) ℂ := fun i j => ψ i * star (ψ j)
  have he (v : PauliLabel n) :
      Matrix.trace ((weylMatrix ζ v).conjTranspose * A) =
        star (expectation ψ (weylMatrix ζ v)) := by
    simp only [Matrix.trace, Matrix.diag, expectation, star_sum, star_mul, star_star, A]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change star (weylMatrix ζ v j i) * _ = _
    ring
  have hA : (∑ i, ∑ j, ‖A i j‖^2) = (∑ x : Config n 3, ‖ψ x‖^2)^2 := by
    simp only [A, norm_mul, norm_star, mul_pow, ← mul_sum]
    rw [← sum_mul, pow_two]
  simpa only [he, norm_star, hA] using weyl_parseval hζ A

end AME113Results
