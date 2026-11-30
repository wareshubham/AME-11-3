import AME113Results.ParentWeylSupport
import AME113Results.ASMixedSwap

/-! The exact cumulative Weyl mass on every actual subsystem of an AME(11,3) state. -/

namespace AME113Results.AMEWeylCumulative

open OpenQuantumProblem35 ParentWeylSupport Finset
open scoped BigOperators Matrix

noncomputable section

theorem ame_purity_small {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 11)) (hS : S.card ≤ 5) :
    AS.purity S ψ = (1/3 : ℝ)^S.card := by
  apply Complex.ofReal_injective
  rw [AS.purity_eq_trace,AS.ame_reduced hψ S hS]
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,
    Matrix.trace_smul,Matrix.trace_one,AS.card_configOn,smul_eq_mul]
  push_cast
  interval_cases hs : S.card <;> norm_num [hs]

/-- Complementary purity supplies the large-subsystem cases; the small
subsystems use their actual flat reductions directly. -/
theorem physical_cumulative_mass {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (S : Finset (Fin 11)) :
    (∑ v : PauliLabel 11 with labelSupport v ⊆ S,
      ‖expectation ψ (weylMatrix ζ v)‖^2) = (3 : ℝ)^(2*S.card-11) := by
  rw [physical_cumulative_parseval hζ]
  by_cases hS : S.card ≤ 5
  · rw [ame_purity_small hψ S hS]
    interval_cases hs : S.card <;> norm_num [hs]
  · have hcard : S.card ≤ 11 := (card_le_card (subset_univ S)).trans_eq (by simp)
    have hc : Sᶜ.card = 11-S.card := by simp [Finset.card_compl]
    have hSc : Sᶜ.card ≤ 5 := by rw [hc]; omega
    rw [← AS.purity_compl S ψ,ame_purity_small hψ Sᶜ hSc,hc]
    interval_cases hs : S.card <;> norm_num [hs]

end
end AME113Results.AMEWeylCumulative
