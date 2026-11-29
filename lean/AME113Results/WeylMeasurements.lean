import AME113Results.WeylSectors
import AME113Results.QutritFourier

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

theorem ternaryCharacter_injective {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    Function.Injective (ternaryCharacter ζ) := fun _ _ h =>
  ZMod.val_injective 3 (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

private theorem trit_neg_double (t : Trit) : -t + -t = t := (by decide : ∀ t : Trit, -t + -t = t) t

private theorem trit_sum_zero (t : Trit) : t + t + t = 0 := (by decide : ∀ t : Trit, t+t+t=0) t

theorem ternaryCharacter_cube {ζ : ℂ} (hζ : ζ^3 = 1) (t : Trit) :
    ternaryCharacter ζ t ^ 3 = 1 := by
  rw [pow_succ, pow_two, ← ternaryCharacter_add hζ, ← ternaryCharacter_add hζ,
    trit_sum_zero, ternaryCharacter_zero]

theorem ternaryCharacter_pow {ζ : ℂ} (hζ : ζ^3 = 1) (t : Trit) (k : ℕ) :
    ternaryCharacter ζ t ^ k = ternaryCharacter ζ ((k : Trit)*t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← ternaryCharacter_add hζ, Nat.cast_succ, add_mul, one_mul]

theorem sum_ternaryCharacter {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    (∑ t : Trit, ternaryCharacter ζ t) = 0 := by
  have h := hζ.pow_eq_one
  have hc : (ζ-1)*(1+ζ+ζ^2) = 0 := by linear_combination h
  have hs := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  rw [show (univ : Finset Trit) = {0,1,2} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  change 1 + (ζ^1 + ζ^2) = 0
  rwa [← add_assoc, pow_one]

/-- The spectral projector for the eigenvalue `ζ^j` of an order-three unitary. -/
noncomputable def ternaryProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ζ : ℂ) (U : Matrix ι ι ℂ) (j : Trit) : Matrix ι ι ℂ :=
  cyclicAverage (ternaryCharacter ζ (-j) • U)

theorem ternaryProjector_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : ζ^3 = 1) (U : Matrix ι ι ℂ) (j : Trit) :
    ternaryProjector ζ U j = (1/3 : ℂ) •
      (1 + ternaryCharacter ζ (-j) • U + ternaryCharacter ζ j • U^2) := by
  rw [ternaryProjector, cyclicAverage, smul_pow, pow_two (ternaryCharacter ζ (-j)),
    ← ternaryCharacter_add hζ, trit_neg_double]

private theorem ternaryProjector_unitary_input {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : ζ^3 = 1) (U : Matrix ι ι ℂ) (hU : U^3 = 1) (j : Trit) :
    (ternaryCharacter ζ (-j) • U)^3 = 1 := by
  rw [smul_pow, ternaryCharacter_cube hζ, hU, one_smul]

theorem ternaryProjector_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : ζ^3 = 1) (U : Matrix ι ι ℂ) (hU : U^3 = 1) (j : Trit) :
    ternaryProjector ζ U j * ternaryProjector ζ U j = ternaryProjector ζ U j :=
  cyclicAverage_idempotent _ (ternaryProjector_unitary_input hζ U hU j)

theorem ternaryProjector_selfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : ζ^3 = 1) (U : Matrix ι ι ℂ) (hU : U^3 = 1)
    (hunit : Uᴴ * U = 1) (j : Trit) : (ternaryProjector ζ U j)ᴴ = ternaryProjector ζ U j := by
  apply cyclicAverage_selfAdjoint _ (ternaryProjector_unitary_input hζ U hU j)
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hunit, smul_smul,
    ternaryCharacter_star hζ, ← ternaryCharacter_add hζ, neg_neg, add_neg_cancel,
    ternaryCharacter_zero, one_smul]

theorem ternaryProjector_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : ζ^3 = 1) (U : Matrix ι ι ℂ) (hU : U^3 = 1) (j : Trit) :
    U * ternaryProjector ζ U j = ternaryCharacter ζ j • ternaryProjector ζ U j := by
  have h := cyclicAverage_fixed _ (ternaryProjector_unitary_input hζ U hU j)
  change (ternaryCharacter ζ (-j) • U) * ternaryProjector ζ U j = ternaryProjector ζ U j at h
  rw [Matrix.smul_mul] at h
  have hh := congrArg (fun M : Matrix ι ι ℂ => ternaryCharacter ζ j • M) h
  rwa [smul_smul, ← ternaryCharacter_add hζ, add_neg_cancel, ternaryCharacter_zero, one_smul] at hh

theorem ternaryProjector_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : ζ^3 = 1) {U V : Matrix ι ι ℂ} (h : Commute U V) (j : Trit) :
    Commute (ternaryProjector ζ U j) V := by
  rw [ternaryProjector_expand hζ]
  change _ * V = V * _
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h.eq, (h.pow_left 2).eq]

theorem sum_ternaryProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (U : Matrix ι ι ℂ) :
    (∑ j : Trit, ternaryProjector ζ U j) = 1 := by
  have hsum := sum_ternaryCharacter hζ
  have hneg : ∑ j : Trit, ternaryCharacter ζ (-j) = 0 :=
    (Equiv.sum_comp (Equiv.neg Trit) (ternaryCharacter ζ)).trans hsum
  ext x y
  simp only [ternaryProjector_expand hζ.pow_eq_one, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    hneg, hsum, zero_mul, add_zero, Finset.sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem sum_ternaryProjector_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (U : Matrix ι ι ℂ) (hU : U^3 = 1) :
    (∑ j : Trit, ternaryCharacter ζ j • ternaryProjector ζ U j) = U := by
  simp_rw [← ternaryProjector_eigen hζ.pow_eq_one U hU, ← Finset.mul_sum,
    sum_ternaryProjector hζ, mul_one]

theorem expectation_ternaryProjector {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (U : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hunit : Uᴴ * U = 1)
    (φ : StateVector n 3) (j : Trit) :
    expectation φ (ternaryProjector ζ U j) = (‖matrixAct (ternaryProjector ζ U j) φ‖^2 : ℂ) := by
  let P := ternaryProjector ζ U j
  calc
    _ = ⟪matrixAct P φ, matrixAct P φ⟫_ℂ := by
      rw [matrixAct_inner_adjoint, matrixAct_mul, ternaryProjector_selfAdjoint hζ U hU hunit,
        ternaryProjector_idempotent hζ U hU, expectation_inner]
    _ = _ := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _

theorem expectation_sum {ι : Type*} {n : ℕ} (φ : StateVector n 3) (s : Finset ι)
    (A : ι → Matrix (Config n 3) (Config n 3) ℂ) :
    expectation φ (∑ j ∈ s, A j) = ∑ j ∈ s, expectation φ (A j) := by
  simp only [expectation, Matrix.sum_apply, mul_sum, sum_mul]
  calc
    _ = ∑ x : Config n 3, ∑ i ∈ s, ∑ y : Config n 3,
        star (φ x) * A i x y * φ y := by
      apply sum_congr rfl
      intro x _
      exact sum_comm
    _ = _ := sum_comm

theorem ternaryProjector_pow_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : ζ^3 = 1) (U : Matrix ι ι ℂ) (hU : U^3 = 1) (j : Trit) (k : ℕ) :
    U^k * ternaryProjector ζ U j = ternaryCharacter ζ j ^ k • ternaryProjector ζ U j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, ternaryProjector_eigen hζ U hU, Matrix.mul_smul,
      ih, smul_smul, pow_succ, mul_comm]

theorem sum_ternaryProjector_weighted_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (U : Matrix ι ι ℂ) (hU : U^3 = 1) (k : ℕ) :
    (∑ j : Trit, ternaryCharacter ζ j ^ k • ternaryProjector ζ U j) = U^k := by
  simp_rw [← ternaryProjector_pow_eigen hζ.pow_eq_one U hU, ← Finset.mul_sum,
    sum_ternaryProjector hζ, mul_one]

theorem expectation_projector_sandwich {n : ℕ}
    (P B : Matrix (Config n 3) (Config n 3) ℂ) (hP : Pᴴ = P) (hPP : P*P = P)
    (hc : Commute P B) (φ : StateVector n 3) :
    expectation (matrixAct P φ) B = expectation φ (B*P) := by
  simp only [expectation_inner, matrixAct_inner_adjoint, matrixAct_mul, hP]
  rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc, hPP]

theorem expectation_ternaryProjector_decompose {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U B : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hunit : Uᴴ * U = 1)
    (hc : Commute U B) (φ : StateVector n 3) (k : ℕ) :
    expectation φ (U^k*B) = ∑ j : Trit, ternaryCharacter ζ j ^ k *
      expectation (matrixAct (ternaryProjector ζ U j) φ) B := by
  have hsum := sum_ternaryProjector_weighted_pow hζ U hU k
  rw [← hsum, Finset.sum_mul, expectation_sum]
  apply sum_congr rfl
  intro j _
  have hcomm := ternaryProjector_commute hζ.pow_eq_one hc j
  rw [expectation_projector_sandwich _ _ (ternaryProjector_selfAdjoint hζ.pow_eq_one U hU hunit j)
    (ternaryProjector_idempotent hζ.pow_eq_one U hU j) hcomm, Matrix.smul_mul,
    expectation_smul, hcomm.eq]

theorem expectation_ternaryProjector_masses {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hunit : Uᴴ * U = 1)
    (φ : StateVector n 3) (k : ℕ) :
    expectation φ (U^k) = ∑ j : Trit, ternaryCharacter ζ j ^ k *
      (‖matrixAct (ternaryProjector ζ U j) φ‖^2 : ℂ) := by
  rw [← sum_ternaryProjector_weighted_pow hζ U hU k, expectation_sum]
  simp only [expectation_smul, expectation_ternaryProjector hζ.pow_eq_one U hU hunit]

theorem expectation_commuting_masses {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U V : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hV : V^3 = 1)
    (hunitU : Uᴴ * U = 1) (hunitV : Vᴴ * V = 1) (hc : Commute U V)
    (φ : StateVector n 3) (a b : ℕ) :
    expectation φ (U^a*V^b) = ∑ j : Trit, ∑ k : Trit, (ternaryCharacter ζ j ^ a *
      ternaryCharacter ζ k ^ b) *
      (‖matrixAct (ternaryProjector ζ V k) (matrixAct (ternaryProjector ζ U j) φ)‖^2 : ℂ) := by
  rw [expectation_ternaryProjector_decompose hζ U (V^b) hU hunitU (hc.pow_right b)]
  apply sum_congr rfl
  intro j _
  rw [expectation_ternaryProjector_masses hζ V hV hunitV, Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- The squared norms of the three spectral components, before normalizing the state. -/
noncomputable def ternaryOutcomeMass {n : ℕ} (ζ : ℂ)
    (U : Matrix (Config n 3) (Config n 3) ℂ) (φ : StateVector n 3) (j : Trit) : ℝ :=
  ‖matrixAct (ternaryProjector ζ U j) φ‖^2

theorem sum_ternaryOutcomeMass {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hunit : Uᴴ * U = 1)
    (φ : StateVector n 3) : (∑ j : Trit, ternaryOutcomeMass ζ U φ j) = ‖φ‖^2 := by
  have h := expectation_ternaryProjector_masses hζ U hU hunit φ 0
  simp only [pow_zero, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
  rw [expectation_inner, matrixAct_one, inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact h.symm

theorem ternaryOutcomeMass_fourier {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hunit : Uᴴ * U = 1)
    (φ : StateVector n 3) (k : ℕ) :
    (∑ j : Trit, ternaryCharacter ζ j ^ k * (ternaryOutcomeMass ζ U φ j : ℂ)) = expectation φ (U^k) := by
  simpa only [ternaryOutcomeMass, Complex.ofReal_pow] using
    (expectation_ternaryProjector_masses hζ U hU hunit φ k).symm

theorem sum_ternary_fourier (ζ : ℂ) (p : Trit → ℝ) :
    (∑ j, ternaryCharacter ζ j * (p j : ℂ)) = ternaryFourier ζ (p 0) (p 1) (p 2) := by
  rw [show (univ : Finset Trit) = {0,1,2} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  change (1 : ℂ)*p 0 + (ζ^1*p 1+ζ^2*p 2) = _
  unfold ternaryFourier
  ring

theorem ternary_mass_eq_of_fourier {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (p q : Trit → ℝ)
    (ht : (∑ j, p j) = ∑ j, q j)
    (hF : (∑ j, ternaryCharacter ζ j * (p j : ℂ)) = ∑ j, ternaryCharacter ζ j * (q j : ℂ)) :
    p = q := by
  have huniv : (univ : Finset Trit) = {0,1,2} := by decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    sum_insert (by decide), sum_insert (by decide), sum_singleton] at ht hF
  change (1 : ℂ)*p 0 + (ζ^1*p 1+ζ^2*p 2) = 1*q 0 + (ζ^1*q 1+ζ^2*q 2) at hF
  have hz : ternaryFourier ζ (p 0-q 0) (p 1-q 1) (p 2-q 2) = 0 := by
    unfold ternaryFourier
    push_cast
    linear_combination hF
  have hn := ternaryFourier_norm_sq hζ (p 0-q 0) (p 1-q 1) (p 2-q 2)
  rw [hz, norm_zero] at hn
  have htot : (p 0-q 0)+(p 1-q 1)+(p 2-q 2) = 0 := by linarith
  have hsq : (p 0-q 0)^2 + (p 1-q 1)^2 + (p 2-q 2)^2 = 0 := by
    linear_combination (1/3 : ℝ) * ((p 0-q 0)+(p 1-q 1)+(p 2-q 2))*htot - (2/3 : ℝ)*hn
  have h0 : p 0 = q 0 := by nlinarith [sq_nonneg (p 1-q 1), sq_nonneg (p 2-q 2), sq_nonneg (p 0-q 0)]
  have h1 : p 1 = q 1 := by nlinarith [sq_nonneg (p 0-q 0), sq_nonneg (p 2-q 2), sq_nonneg (p 1-q 1)]
  have h2 : p 2 = q 2 := by linarith
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := (show ∀ j : Trit, j = 0 ∨ j = 1 ∨ j = 2 by decide) j
  rcases hj with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem ternaryOutcomeMass_deviation {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hunit : Uᴴ * U = 1)
    (φ : StateVector n 3) (hφ : ‖φ‖ = 1) (j : Trit) :
    |ternaryOutcomeMass ζ U φ j - 1/3| ≤ (2/3) * ‖expectation φ U‖ := by
  let q := ternaryOutcomeMass ζ U φ
  have huniv : (univ : Finset Trit) = {0,1,2} := by decide
  have ht := sum_ternaryOutcomeMass hζ U hU hunit φ
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton, hφ, one_pow] at ht
  have h := expectation_ternaryProjector_masses hζ U hU hunit φ 1
  simp only [pow_one, ← Complex.ofReal_pow] at h
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  have hF : expectation φ U = ternaryFourier ζ (q 0) (q 1) (q 2) := by
    rw [h]
    change (1 : ℂ)*(q 0 : ℂ) + (ζ^1*(q 1 : ℂ) + ζ^2*(q 2 : ℂ)) = _
    unfold ternaryFourier
    ring
  have hsum : q 0 + q 1 + q 2 = 1 := by change q 0 + (q 1 + q 2) = 1 at ht; linarith
  obtain ⟨h0,h1,h2⟩ := ternaryFourier_outcome_deviation hζ (q 0) (q 1) (q 2) hsum
  rw [hF]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := (show ∀ j : Trit, j = 0 ∨ j = 1 ∨ j = 2 by decide) j
  rcases hj with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

end AME113Results
