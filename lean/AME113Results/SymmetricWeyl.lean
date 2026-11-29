import AME113Results.WeylMeasurements

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

/-- Weyl phases chosen to multiply additively on every isotropic subspace. -/
noncomputable def symmetricWeyl {n : ℕ} (ζ : ℂ) (u : PauliLabel n) :
    Matrix (Config n 3) (Config n 3) ℂ :=
  ternaryCharacter ζ (-weylProductPhase u u) • weylMatrix ζ u

theorem symmetricWeyl_zero {n : ℕ} (ζ : ℂ) :
    symmetricWeyl ζ (0 : PauliLabel n) = 1 := by
  rw [symmetricWeyl, weyl_identity]
  simp [weylProductPhase]

theorem symmetricWeyl_mul {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u v : PauliLabel n) :
    symmetricWeyl ζ u * symmetricWeyl ζ v =
      ternaryCharacter ζ (commutation u v) • symmetricWeyl ζ (u+v) := by
  simp only [symmetricWeyl, Matrix.smul_mul, Matrix.mul_smul, weyl_mul hζ, smul_smul,
    ← ternaryCharacter_add hζ]
  congr 2
  unfold weylProductPhase commutation
  simp only [← sum_neg_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  have hthree : (3 : Trit) = 0 := by decide
  linear_combination ((v i).1 * (u i).2) * hthree

theorem symmetricWeyl_mul_of_commutation_zero {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    {u v : PauliLabel n} (h : commutation u v = 0) :
    symmetricWeyl ζ u * symmetricWeyl ζ v = symmetricWeyl ζ (u+v) := by
  rw [symmetricWeyl_mul hζ, h, ternaryCharacter_zero, one_smul]

theorem symmetricWeyl_pow_three {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u : PauliLabel n) :
    symmetricWeyl ζ u ^ 3 = 1 := by
  rw [symmetricWeyl, smul_pow, ternaryCharacter_cube hζ, weyl_pow_three hζ, one_smul]

theorem symmetricWeyl_unitary {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u : PauliLabel n) :
    (symmetricWeyl ζ u)ᴴ * symmetricWeyl ζ u = 1 := by
  rw [symmetricWeyl, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    weyl_conjTranspose_mul_self hζ, smul_smul, ternaryCharacter_star hζ,
    ← ternaryCharacter_add hζ, neg_add_cancel, ternaryCharacter_zero, one_smul]

theorem symmetricWeyl_expectation_norm {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (φ : StateVector n 3) (u : PauliLabel n) :
    ‖expectation φ (symmetricWeyl ζ u)‖ = ‖expectation φ (weylMatrix ζ u)‖ := by
  rw [symmetricWeyl, expectation_smul, norm_mul, ternaryCharacter_norm hζ, one_mul]

theorem symmetricWeyl_pow {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u : PauliLabel n) (k : ℕ) :
    symmetricWeyl ζ u ^ k = symmetricWeyl ζ ((k : Trit) • u) := by
  induction k with
  | zero => simp [symmetricWeyl_zero]
  | succ k ih =>
    rw [pow_succ, ih, symmetricWeyl_mul_of_commutation_zero hζ, Nat.cast_succ, add_smul, one_smul]
    rw [← pauliForm_apply, map_smul, LinearMap.smul_apply, pauliForm_isAlt, smul_zero]

theorem symmetricWeyl_commute_weyl {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    {u v : PauliLabel n} (h : commutation u v = 0) : Commute (symmetricWeyl ζ u) (weylMatrix ζ v) := by
  change _ * _ = _ * _
  rw [symmetricWeyl, Matrix.smul_mul, Matrix.mul_smul, weyl_commutation hζ u v, h,
    neg_zero, ternaryCharacter_zero, one_smul]

theorem symmetricWeyl_commute {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    {u v : PauliLabel n} (h : commutation u v = 0) : Commute (symmetricWeyl ζ u) (symmetricWeyl ζ v) := by
  change _ * _ = _ * _
  rw [show symmetricWeyl ζ v = ternaryCharacter ζ (-weylProductPhase v v) • weylMatrix ζ v from rfl,
    Matrix.mul_smul, Matrix.smul_mul, (symmetricWeyl_commute_weyl hζ h).eq]

theorem weyl_eigen_of_symmetricWeyl_eigen {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (φ : StateVector n 3) {c : ℂ}
    (h : matrixAct (symmetricWeyl ζ u) φ = c • φ) :
    ∃ z : ℂ, weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = z • (φ : Config n 3 → ℂ) := by
  let s := ternaryCharacter ζ (-weylProductPhase u u)
  have hn : s ≠ 0 := by
    have hs := ternaryCharacter_norm hζ (-weylProductPhase u u)
    change ‖s‖ = 1 at hs
    intro hz
    simp [hz] at hs
  change matrixAct (s • weylMatrix ζ u) φ = c • φ at h
  rw [matrixAct_matrix_smul] at h
  refine ⟨s⁻¹*c, ?_⟩
  have he := congrArg (fun x : StateVector n 3 => s⁻¹ • x) h
  rw [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_smul] at he
  exact congrArg (fun x : StateVector n 3 => (x : Config n 3 → ℂ)) he

theorem symmetricWeyl_outcomeMass_neg {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (u : PauliLabel n) (φ : StateVector n 3) (j : Trit) :
    ternaryOutcomeMass ζ (symmetricWeyl ζ (-u)) φ j =
      ternaryOutcomeMass ζ (symmetricWeyl ζ u) φ (-j) := by
  let q := ternaryOutcomeMass ζ (symmetricWeyl ζ u) φ
  have hsum (v : PauliLabel n) := sum_ternaryOutcomeMass hζ _
    (symmetricWeyl_pow_three hζ.pow_eq_one v) (symmetricWeyl_unitary hζ.pow_eq_one v) φ
  have hF (v : PauliLabel n) (k : ℕ) := ternaryOutcomeMass_fourier hζ _
    (symmetricWeyl_pow_three hζ.pow_eq_one v) (symmetricWeyl_unitary hζ.pow_eq_one v) φ k
  have h : ternaryOutcomeMass ζ (symmetricWeyl ζ (-u)) φ = fun j => q (-j) := by
    apply ternary_mass_eq_of_fourier hζ
    · rw [hsum]
      exact ((Equiv.sum_comp (Equiv.neg Trit) q).trans (hsum u)).symm
    · have hv : (∑ j : Trit, ternaryCharacter ζ j * (q (-j) : ℂ)) =
          ∑ j : Trit, ternaryCharacter ζ j ^ 2 * (q j : ℂ) := by
        calc
          _ = ∑ j : Trit, ternaryCharacter ζ (-j) * (q j : ℂ) := by
            simpa only [Equiv.neg_apply, neg_neg] using
              (Equiv.sum_comp (Equiv.neg Trit) (fun j => ternaryCharacter ζ (-j) * (q j : ℂ)))
          _ = _ := by
            apply sum_congr rfl
            intro j _
            rw [ternaryCharacter_pow hζ.pow_eq_one]
            rw [(show ∀ j : Trit, ((2 : ℕ) : Trit) * j = -j by decide) j]
      have hneg : symmetricWeyl ζ u ^ 2 = symmetricWeyl ζ (-u) := by
        rw [symmetricWeyl_pow hζ.pow_eq_one, show ((2 : ℕ) : Trit) = -1 by decide, neg_smul, one_smul]
      have h0 := hF (-u) 1
      simp only [pow_one] at h0
      rw [h0, hv, hF u 2, hneg]
  exact congrFun h j

end AME113Results
