import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace AME113Results

/-- The nontrivial Fourier coefficient of three real masses on the ternary outcomes. -/
noncomputable def ternaryFourier (ζ : ℂ) (a b c : ℝ) : ℂ := a + b*ζ + c*ζ^2

theorem ternaryFourier_norm_sq {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a b c : ℝ) :
    ‖ternaryFourier ζ a b c‖^2 = a^2 + b^2 + c^2 - a*b - a*c - b*c := by
  have hζ3 : ζ^3 = 1 := hζ.pow_eq_one
  have hζ4 : ζ^4 = ζ := by rw [pow_succ, hζ3, one_mul]
  have hζn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ3 (by decide)
  have hm : ζ * star ζ = 1 := by
    change ζ * (starRingEnd ℂ) ζ = 1
    rw [Complex.mul_conj', hζn]
    norm_num
  have hs : star ζ = ζ^2 := by
    calc
      star ζ = (ζ^2 * ζ) * star ζ := by rw [← pow_succ, hζ3, one_mul]
      _ = ζ^2 := by rw [mul_assoc, hm, mul_one]
  have hs2 : star (ζ^2) = ζ := by
    rw [← hs, star_star]
  have hcycle : ζ + ζ^2 = -1 := by
    have hh : (ζ - 1) * (ζ + ζ^2 + 1) = 0 := by linear_combination hζ3
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide))))
  have hreal (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
  let w := ternaryFourier ζ a b c
  have hformula : w * star w =
      ((a : ℂ)^2 + (b : ℂ)^2 + (c : ℂ)^2 - a*b - a*c - b*c) := by
    simp only [w, ternaryFourier, star_add, star_mul, hreal, hs2, hs]
    linear_combination ((b : ℂ)^2 + (c : ℂ)^2) * hζ3 +
      ((b : ℂ)*c) * hζ4 + ((a : ℂ)*b + (a : ℂ)*c + (b : ℂ)*c) * hcycle
  have hconj : w * star w = (‖w‖ : ℂ)^2 := Complex.mul_conj' w
  rw [hconj] at hformula
  exact_mod_cast hformula

/-- For normalized masses, the Fourier weight is the sum of the three
squared deviations from uniformity multiplied by 3/2. -/
theorem ternaryFourier_normalized_weight {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (a b c : ℝ) (h : a + b + c = 1) :
    ‖ternaryFourier ζ a b c‖^2 =
      (3/2) * ((a-1/3)^2 + (b-1/3)^2 + (c-1/3)^2) := by
  rw [ternaryFourier_norm_sq hζ]
  linear_combination (-(a+b+c-1)/2) * h

/-- The mass of any one outcome is within two thirds of the Fourier modulus
of the uniform value. -/
theorem ternaryFourier_outcome_deviation {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (a b c : ℝ) (h : a + b + c = 1) :
    |a-1/3| ≤ (2/3) * ‖ternaryFourier ζ a b c‖ ∧
    |b-1/3| ≤ (2/3) * ‖ternaryFourier ζ a b c‖ ∧
    |c-1/3| ≤ (2/3) * ‖ternaryFourier ζ a b c‖ := by
  have hn := ternaryFourier_normalized_weight hζ a b c h
  have hnonneg : 0 ≤ (2/3 : ℝ) * ‖ternaryFourier ζ a b c‖ := by positivity
  have h₁ : ((2/3) * ‖ternaryFourier ζ a b c‖)^2 - (a-1/3)^2 = (b-c)^2/3 := by
    linear_combination (4/9 : ℝ)*hn - ((a-b-c+1/3)/3)*h
  have h₂ : ((2/3) * ‖ternaryFourier ζ a b c‖)^2 - (b-1/3)^2 = (a-c)^2/3 := by
    linear_combination (4/9 : ℝ)*hn - ((b-a-c+1/3)/3)*h
  have h₃ : ((2/3) * ‖ternaryFourier ζ a b c‖)^2 - (c-1/3)^2 = (a-b)^2/3 := by
    linear_combination (4/9 : ℝ)*hn - ((c-a-b+1/3)/3)*h
  refine ⟨?_, ?_, ?_⟩
  · exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (b-c)]) hnonneg
  · exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (a-c)]) hnonneg
  · exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (a-b)]) hnonneg

end AME113Results
