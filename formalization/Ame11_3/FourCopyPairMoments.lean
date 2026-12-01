import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators

namespace Ame11_3.FourCopyPairMoments

abbrev SwapWeight := Fin 12

/-- The Fourier coefficient of the putative AME two-copy swap moments,
scaled by 2^11 * 3^5. A weight counts negative outcomes of local swaps. -/
def scaledSwapProbability (b : SwapWeight) : ℤ :=
  ∑ k ∈ Finset.range 12,
    (3 : ℤ) ^ (5 - min k (11 - k)) *
      ∑ j ∈ Finset.range (min k b.val + 1),
        (-1 : ℤ) ^ j * (Nat.choose b.val j : ℤ) *
          (Nat.choose (11 - b.val) (k - j) : ℤ)

private def expected (b : SwapWeight) : ℤ :=
  (([11112, 0, 2904, 0, 712, 0, 184, 0, 40, 0, 24, 0] : List ℤ)[b.val]?).getD 0

/-- Exact per-pattern swap probabilities in order of negative weight. -/
theorem scaledSwapProbability_table :
    ∀ b : SwapWeight, scaledSwapProbability b = expected b := by
  decide +kernel

/-- The proposed swap outcome distribution has the correct total mass. -/
theorem scaledSwapProbability_normalized :
    (∑ b : SwapWeight, (Nat.choose 11 b.val : ℤ) * scaledSwapProbability b) = 497664 := by
  decide +kernel

/-- The distribution places no mass on odd swap parity. -/
theorem scaledSwapProbability_odd :
    ∀ b : SwapWeight, b.val % 2 = 1 → scaledSwapProbability b = 0 := by
  decide +kernel

/-- Summing the outside swap signs gives the expected independent
five-site sign marginal. The integer scaling is the same as above. -/
theorem scaledSwapProbability_five_site_marginal :
    ∀ a : Fin 6,
      (∑ r : Fin 7, (Nat.choose 6 r.val : ℤ) *
        scaledSwapProbability ⟨a.val + r.val, by omega⟩) =
      (2 : ℤ)^11 * 2^(5 - a.val) := by
  decide +kernel

end Ame11_3.FourCopyPairMoments
