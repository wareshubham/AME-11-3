import AME113Results.ASConditionalMarginals
import AME113Results.ConditionalAntisymmetric

/-! The mixed swap coefficient forced by the physical AME flag. -/

namespace AME113Results.AS

set_option backward.isDefEq.respectTransparency false

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

/-- Contract one copy with a conditional vector and the other with the actual
rank-three conditional Schmidt projector. -/
def mixedBranchOverlap (S : Finset (Fin 10)) (ψ : StateVector 11 3)
    (x : Fin 3 → ℂ) : ℂ :=
  3 * ∑ a : Fin 3, swapExpectation S (conditionalAmplitude ψ x)
    (fun z => ψ (Fin.cons a z))

theorem mixedBranchOverlap_small {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3)
    (S : Finset (Fin 10)) (hS : S.card ≤ 5) :
    mixedBranchOverlap S ψ x = 3 * (1/3 : ℂ)^S.card := by
  classical
  unfold mixedBranchOverlap
  simp_rw [swapExpectation_eq_trace]
  have hr (a : Fin 3) :
      reduced S (fun z => ψ (Fin.cons a z)) = branchReduced S ψ a a := rfl
  simp_rw [hr]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ame_sum_branchReduced hψ S hS,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, reduced_trace]
  simp_rw [AME113.mul_star_self_eq]
  rw [← Complex.ofReal_sum, conditional_normalized hψ x hx]
  simp

theorem mixedBranchOverlap_compl_small {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3)
    (S : Finset (Fin 10)) (hS : S.card ≤ 4) :
    mixedBranchOverlap Sᶜ ψ x = (1/3 : ℂ)^S.card := by
  classical
  unfold mixedBranchOverlap
  simp_rw [swapExpectation_compl_eq_crossReduced,
    conditional_crossReduced hψ x _ S hS]
  have hn (a : Fin 3) :
      (∑ u : ConfigOn S 3, ∑ v : ConfigOn S 3,
        ‖if u=v then x a * (1/3 : ℂ)^(S.card+1) else 0‖^2) =
        (3 : ℝ)^S.card * (‖x a‖^2 * ((1/3 : ℝ)^(S.card+1))^2) := by
    simp only [apply_ite, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      sum_ite_eq, mem_univ, if_true, sum_const, card_univ, card_configOn,
      nsmul_eq_mul, norm_mul, norm_pow, mul_pow, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  simp_rw [hn]
  rw [← Complex.ofReal_sum]
  have hs : (∑ a : Fin 3, (3 : ℝ)^S.card *
      (‖x a‖^2 * ((1/3 : ℝ)^(S.card+1))^2)) =
      (3 : ℝ)^S.card * (3 * ((1/3 : ℝ)^(S.card+1))^2) := by
    rw [← mul_sum, ← sum_mul, hx]
  rw [hs]
  have he : (3 : ℝ) * ((3 : ℝ)^S.card * (3 * ((1/3 : ℝ)^(S.card+1))^2)) =
      (1/3 : ℝ)^S.card := by
    rw [pow_succ]
    calc
      _ = ((3 : ℝ)^S.card * (1/3 : ℝ)^S.card) * (1/3 : ℝ)^S.card := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have hec := congrArg (fun r : ℝ => (r : ℂ)) he
  push_cast at hec ⊢
  exact hec

theorem mixedBranchOverlap_large {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3)
    (S : Finset (Fin 10)) (hS : 6 ≤ S.card) :
    mixedBranchOverlap S ψ x = (1/3 : ℂ)^(10-S.card) := by
  have hc : Sᶜ.card = 10-S.card := by simp [Finset.card_compl]
  have h := mixedBranchOverlap_compl_small hψ x hx Sᶜ (by rw [hc]; omega)
  simpa only [compl_compl, hc] using h

/-- The row trace of the compressed all-antisymmetric projector, computed from
actual AME marginals on both sides of every cut. -/
theorem mixed_antisymmetric_coefficient {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3) :
    (∑ S : Finset (Fin 10), (-1 : ℂ)^S.card * mixedBranchOverlap S ψ x) / 1024 =
      (1/6912 : ℂ) := by
  classical
  have he (S : Finset (Fin 10)) :
      mixedBranchOverlap S ψ x =
        if S.card ≤ 5 then 3 * (1/3 : ℂ)^S.card else (1/3 : ℂ)^(10-S.card) := by
    by_cases hS : S.card ≤ 5
    · rw [if_pos hS, mixedBranchOverlap_small hψ x hx S hS]
    · rw [if_neg hS, mixedBranchOverlap_large hψ x hx S (by omega)]
  simp_rw [he]
  rw [← powerset_univ]
  rw [sum_powerset_apply_card (fun k : ℕ =>
    (-1 : ℂ)^k * (if k ≤ 5 then 3 * (1/3 : ℂ)^k else (1/3 : ℂ)^(10-k)))]
  norm_num [Finset.sum_range_succ, Nat.choose]

end
end AME113Results.AS
