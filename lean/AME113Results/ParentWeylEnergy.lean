import AME113Results.ParentProjectorTwirl

/-! The exact sum of the energies of the ninety-nine physical Weyl trials. -/

namespace AME113Results.ParentWeylTrials

open OpenQuantumProblem35 Finset ParentHamiltonianPhysical
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem expectation_conjugate {n : ℕ} (ψ : StateVector n 3)
    (W A : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation (matrixAct W ψ) A = expectation ψ (Wᴴ * A * W) := by
  simp only [expectation_inner, matrixAct_inner_adjoint, matrixAct_mul, Matrix.mul_assoc]

theorem expectation_sub {n : ℕ} (ψ : StateVector n 3)
    (A B : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation ψ (A-B) = expectation ψ A - expectation ψ B := by
  simp only [expectation, Matrix.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem expectation_one {n : ℕ} (ψ : StateVector n 3) :
    expectation ψ 1 = (‖ψ‖^2 : ℂ) := by
  rw [expectation_inner, matrixAct_one, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem parent_trial_projector_sum {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) (i : Fin 11) :
    (∑ u : Trit × Trit, expectation (trial ζ ψ i u) (parentProjector ψ D)) =
      if i ∈ D.val then (3 : ℂ) else 9 := by
  classical
  simp only [trial, expectation_conjugate]
  rw [← expectation_sum]
  by_cases hi : i ∈ D.val
  · rw [if_pos hi, parentProjector_twirl_mem hζ hψ D i hi, expectation_smul,
      expectation_one, hψ.1]
    norm_num
  · rw [if_neg hi, parentProjector_twirl_not_mem hζ ψ D i hi, expectation_smul,
      expectation_inner]
    have hf : matrixAct (parentProjector ψ D) ψ = ψ := by
      apply PiLp.ext
      exact congrFun (parentProjector_mulVec_state hψ D)
    rw [hf, inner_self_eq_norm_sq_to_K, hψ.1]
    norm_num

theorem parent_trial_penalty_sum {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) (i : Fin 11) :
    (∑ u : Trit × Trit, expectation (trial ζ ψ i u) (1-parentProjector ψ D)) =
      if i ∈ D.val then (6 : ℂ) else 0 := by
  classical
  simp only [expectation_sub, sum_sub_distrib]
  rw [parent_trial_projector_sum hζ hψ D i]
  have hn (u : Trit × Trit) : expectation (trial ζ ψ i u) 1 = 1 := by
    rw [expectation_one, trial, matrixAct_norm_of_unitary _
      (weyl_conjTranspose_mul_self hζ.pow_eq_one _), hψ.1]
    norm_num
  simp only [hn, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  split_ifs <;> norm_num

theorem parent_trial_energy_sum_complex {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    (∑ i : Fin 11, ∑ u : Trit × Trit,
      expectation (trial ζ ψ i u) (parentHamiltonian ψ)) = 36 := by
  classical
  simp only [parentHamiltonian, expectation_smul, expectation_sum, ← mul_sum]
  have hinner (i : Fin 11) :
      (∑ u : Trit × Trit, ∑ D : SixSet,
        expectation (trial ζ ψ i u) (1-parentProjector ψ D)) =
      ∑ D : SixSet, ∑ u : Trit × Trit,
        expectation (trial ζ ψ i u) (1-parentProjector ψ D) := sum_comm
  simp_rw [hinner]
  rw [sum_comm]
  simp_rw [parent_trial_penalty_sum hζ hψ]
  have hs (D : SixSet) : (∑ i : Fin 11, if i ∈ D.val then (6 : ℂ) else 0) = 36 := by
    norm_num [D.property]
  simp only [hs, sum_const, card_univ, SixSiteCuts.card_cut, nsmul_eq_mul]
  norm_num

theorem parent_trial_energy_sum {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    (∑ i : Fin 11, ∑ u : Trit × Trit,
      (expectation (trial ζ ψ i u) (parentHamiltonian ψ)).re) = 36 := by
  have h := congrArg Complex.re (parent_trial_energy_sum_complex hζ hψ)
  simpa only [Complex.re_sum, Complex.re_ofNat] using h

end
end AME113Results.ParentWeylTrials
