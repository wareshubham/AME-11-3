import AME113Results.FourierRobustDensity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact real constants for the physical noncommutation proof. -/

namespace AME113Results.NCRoundingConstants

noncomputable section

def eta : ℝ := 1/4645327501
def epsilon : ℝ := Real.sqrt (12*eta/(1-eta))
def xi : ℝ := 685*epsilon

theorem epsilon_nonneg : 0 ≤ epsilon := Real.sqrt_nonneg _
theorem epsilon_sq : epsilon^2 = 12*eta/(1-eta) := by
  apply Real.sq_sqrt
  norm_num [eta]

theorem epsilon_small : 48*epsilon^2 < (1/4 : ℝ) := by rw [epsilon_sq]; norm_num [eta]

theorem local_mu_small : 6*epsilon < (1/290 : ℝ) := by
  apply (sq_lt_sq₀ (mul_nonneg (by norm_num) epsilon_nonneg) (by norm_num)).mp
  rw [mul_pow,epsilon_sq]
  norm_num [eta]

theorem xi_nonneg : 0 ≤ xi := mul_nonneg (by norm_num) epsilon_nonneg

theorem xi_sq : xi^2 = (1/825 : ℝ) := by rw [xi,mul_pow,epsilon_sq]; norm_num [eta]

theorem four_xi_gap : 16*xi^2 < (3 : ℝ) := by rw [xi_sq]; norm_num

theorem nine_mass : 1-9*xi^2/3 = (274/275 : ℝ) := by rw [xi_sq]; norm_num

theorem eleven_mass_large : (7/8 : ℝ) ≤ 1-11*xi^2/3 := by rw [xi_sq]; norm_num

end
end AME113Results.NCRoundingConstants
