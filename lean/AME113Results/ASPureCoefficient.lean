import AME113Results.ASMixedCoefficient

/-! The all-antisymmetric expectation and the actual averaged five-cut defect. -/

namespace AME113Results.AS

set_option backward.isDefEq.respectTransparency false

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

def fiveCuts : Finset (Finset (Fin 10)) := (univ : Finset (Fin 10)).powersetCard 5

@[simp] theorem mem_fiveCuts (S : Finset (Fin 10)) : S ∈ fiveCuts ↔ S.card = 5 := by
  simp [fiveCuts]

theorem card_fiveCuts : fiveCuts.card = 252 := by
  norm_num [fiveCuts, card_powersetCard, Nat.choose]

/-- Average of the physical five-site reduced-density purity defects. -/
def conditionalAverageDefect (ψ : StateVector 11 3) (x : Fin 3 → ℂ) : ℝ :=
  (∑ S ∈ fiveCuts, (243 * purity S (conditionalAmplitude ψ x) - 1)) / 252

/-- The two-copy all-antisymmetric expectation, expressed by its swap expansion. -/
def antisymmetricValue (v : Config 10 3 → ℂ) : ℝ :=
  (∑ S : Finset (Fin 10), (-1 : ℝ)^S.card * purity S v) / 1024

theorem antisymmetricValue_eq_swap (v : Config 10 3 → ℂ) :
    (antisymmetricValue v : ℂ) =
      (∑ S : Finset (Fin 10), (-1 : ℂ)^S.card * swapExpectation S v v) / 1024 := by
  simp [antisymmetricValue, swapExpectation_self, Complex.ofReal_sum]

private def fixedPurity (k : ℕ) : ℝ :=
  if k ≤ 4 then (1/3 : ℝ)^k else if 6 ≤ k then (1/3 : ℝ)^(10-k) else 0

private theorem sum_fixedPurity :
    (∑ S : Finset (Fin 10), (-1 : ℝ)^S.card * fixedPurity S.card) = 44/27 := by
  rw [← powerset_univ, sum_powerset_apply_card (fun k : ℕ => (-1 : ℝ)^k * fixedPurity k)]
  norm_num [fixedPurity, Finset.sum_range_succ, Nat.choose]

theorem conditional_purity_complementary {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3)
    (S : Finset (Fin 10)) (hS : 6 ≤ S.card) :
    purity S (conditionalAmplitude ψ x) = (1/3 : ℝ)^(10-S.card) := by
  have hc : Sᶜ.card = 10-S.card := by simp [Finset.card_compl]
  rw [← purity_compl]
  rw [ame_conditional_purity hψ x hx Sᶜ (by rw [hc]; omega), hc]

/-- Every fixed-cardinality term in the pure-state swap expansion is derived
from an actual AME marginal or its complementary reduction. -/
theorem antisymmetric_purity_identity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3) :
    1024 * antisymmetricValue (conditionalAmplitude ψ x) =
      44/27 - ∑ S ∈ fiveCuts, purity S (conditionalAmplitude ψ x) := by
  classical
  have he (S : Finset (Fin 10)) :
      (-1 : ℝ)^S.card * purity S (conditionalAmplitude ψ x) =
        (-1 : ℝ)^S.card * fixedPurity S.card -
          if S.card = 5 then purity S (conditionalAmplitude ψ x) else 0 := by
    by_cases hsmall : S.card ≤ 4
    · rw [ame_conditional_purity hψ x hx S hsmall]
      simp [fixedPurity, hsmall, show S.card ≠ 5 by omega]
    · by_cases hfive : S.card = 5
      · norm_num [fixedPurity, hfive]
      · have hlarge : 6 ≤ S.card := by omega
        rw [conditional_purity_complementary hψ x hx S hlarge]
        simp [fixedPurity, hsmall, hlarge, hfive]
  have hmid : (∑ S : Finset (Fin 10),
      if S.card = 5 then purity S (conditionalAmplitude ψ x) else 0) =
      ∑ S ∈ fiveCuts, purity S (conditionalAmplitude ψ x) := by
    rw [← sum_filter]
    congr 1
    ext S
    simp
  unfold antisymmetricValue
  simp_rw [he]
  rw [sum_sub_distrib, sum_fixedPurity, hmid]
  ring

/-- The averaged defect is an affine function of the actual antisymmetric
projection probability. -/
theorem conditionalAverageDefect_eq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3) :
    conditionalAverageDefect ψ x =
      4/7 - (6912/7) * antisymmetricValue (conditionalAmplitude ψ x) := by
  have h := antisymmetric_purity_identity hψ x hx
  unfold conditionalAverageDefect
  simp only [sum_sub_distrib, ← mul_sum]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_fiveCuts]
  linarith

end
end AME113Results.AS
