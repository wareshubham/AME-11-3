import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Choose.Basic

namespace AME113Results

open Finset

/-- The grouped two-copy swap expression per labeled antisymmetric pattern. -/
def twoCopySwapProbability (n d k : ℕ) : ℚ :=
  (∑ a ∈ range (k+1), ∑ b ∈ range (n-k+1),
    (-1 : ℚ)^a * k.choose a * (n-k).choose b /
      (d : ℚ)^(min (a+b) (n-(a+b)))) / (2:ℚ)^n

def elevenQutritSwapNumerators (k : Fin 12) : ℚ :=
  (#[1389,0,363,0,89,0,23,0,5,0,3,0] : Array ℚ)[k.val]!

/-- The exact per-pattern eleven-qutrit table. -/
theorem elevenQutritSwapProbabilities :
    ∀ k : Fin 12, twoCopySwapProbability 11 3 k.val = elevenQutritSwapNumerators k / 62208 := by
  decide +kernel

theorem elevenQutritSwap_normalized :
    (∑ k : Fin 12, ((11 : ℕ).choose k.val : ℚ) * twoCopySwapProbability 11 3 k.val) = 1 := by
  decide +kernel

/-- The same expression detects the four-qubit obstruction in the all-antisymmetric sector. -/
theorem fourQubitSwap_negative_control : twoCopySwapProbability 4 2 4 = -1/32 := by
  decide +kernel

end AME113Results
