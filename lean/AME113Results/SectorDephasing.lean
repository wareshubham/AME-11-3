import AME113Results.WeylDephasing
import AME113Results.WeylEigenvectors

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

/-- The labels commuting with the chosen eigenlabels. -/
def CentralizingLabel {n : ℕ} {K : Type*} (generator : K → PauliLabel n) :=
  {u : PauliLabel n // ∀ a, commutation u (generator a) = 0}

/-- The physical dephasing equation descends along a complete coset
parametrization. This proof needs only physical expectations and does
not use a choice of logical Hilbert-space basis. -/
theorem sector_commuting_expectation_sum {n k : ℕ} {K : Type*} [Fintype K] [Nonempty K]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (ψ : StateVector n 3)
    (hψ : ∑ x : Config n 3, ‖ψ x‖^2 = 1)
    (generator : K → PauliLabel n) (rep : PauliLabel k → PauliLabel n)
    (heigen : ∀ a, ∃ c : ℂ,
      weylMatrix ζ (generator a) *ᵥ (ψ : Config n 3 → ℂ) = c • (ψ : Config n 3 → ℂ))
    (e : K × PauliLabel k ≃ CentralizingLabel generator)
    (hreps : ∀ a u, (e (a,u)).val = rep u + generator a)
    (hcomm : ∀ a u v, commutation (e (a,u)).val (rep v) = 0 ↔ commutation u v = 0)
    (hcard : Fintype.card K * Fintype.card (Config k 3) = Fintype.card (Config n 3))
    (v : PauliLabel k) :
    3 * (∑ u : PauliLabel k with commutation u v = 0,
      ‖expectation ψ (weylMatrix ζ (rep u))‖^2) =
      (Fintype.card (Config k 3) : ℝ) * (1 + 2 * ‖expectation ψ (weylMatrix ζ (rep v))‖^2) := by
  classical
  let weight (u : PauliLabel n) := ‖expectation ψ (weylMatrix ζ u)‖^2
  let f (u : PauliLabel n) := if commutation u (rep v) = 0 then weight u else 0
  let g (u : PauliLabel k) := if commutation u v = 0 then weight (rep u) else 0
  have hzero (u : PauliLabel n) (hu : ¬∀ a, commutation u (generator a) = 0) : f u = 0 := by
    obtain ⟨a, ha⟩ := not_forall.mp hu
    obtain ⟨c, hc⟩ := heigen a
    simp [f, weight, weyl_noncommuting_expectation_zero hζ ψ hψ u (generator a) hc ha]
  have hweight (a : K) (u : PauliLabel k) : weight (e (a,u)).val = weight (rep u) := by
    obtain ⟨c, hc⟩ := heigen a
    simp only [hreps, weight, weyl_expectation_norm_add_eigenlabel hζ.pow_eq_one ψ hψ _ _ hc]
  have hfe (a : K) (u : PauliLabel k) : f (e (a,u)).val = g u := by
    simp only [f, g, hcomm, hweight]
  let central : Finset (PauliLabel n) := univ.filter fun u => ∀ a, commutation u (generator a) = 0
  let _ : Fintype (CentralizingLabel generator) := Fintype.ofEquiv (K × PauliLabel k) e
  have hsum : (∑ u : PauliLabel n, f u) = (Fintype.card K : ℝ) * ∑ u : PauliLabel k, g u := by
    calc
      _ = ∑ u ∈ central, f u := by
        symm
        apply sum_subset (subset_univ _)
        intro u _ hu
        exact hzero u (by simpa [central] using hu)
      _ = ∑ z : CentralizingLabel generator, f z.val :=
        sum_subtype central (by intro u; simp [central]) f
      _ = ∑ au : K × PauliLabel k, f (e au).val := (e.sum_comp (fun z => f z.val)).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [hfe, sum_const, card_univ, nsmul_eq_mul]
  have hn := weyl_commuting_expectation_sum hζ ψ hψ (rep v)
  rw [Finset.sum_filter] at hn
  change 3 * (∑ u : PauliLabel n, f u) =
    (Fintype.card (Config n 3) : ℝ) * (1 + 2*weight (rep v)) at hn
  rw [hsum] at hn
  have hc : (Fintype.card K : ℝ) * (Fintype.card (Config k 3) : ℝ) =
      (Fintype.card (Config n 3) : ℝ) := by exact_mod_cast hcard
  rw [← hc, mul_assoc, mul_left_comm] at hn
  have hz : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  have hd := mul_left_cancel₀ hz hn
  rw [Finset.sum_filter]
  exact hd

end AME113Results
