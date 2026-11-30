import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# The exact norm bound for twelfth-root Weyl numerators

We represent `a + b ω + i (c + d ω)` by four integer coordinates, with
`ω = (-1 + sqrt(3) i)/2`.  The product of the two conjugate squared
absolute values is an integer.  Irrationality of sqrt(3) proves that
neither embedding vanishes unless all four coordinates vanish.  Thus a
nonzero numerator whose other embedding is a sum of 27 unit complex
numbers has squared absolute value at least 1/729, and its normalized
Weyl expectation has squared absolute value at least 1/531441.

This module does NOT assert that every phase assignment has a nonzero
Weyl graph.  The finite orbit reduction and exhaustive sign certificate
in the companion paper are independently executable certificates, not
Lean theorems in this release.  The Clifford-encoding and marginal-purity
bridges also remain part of the analytical proof.
-/

namespace AME113Results.TwelfthRootNorm

open Finset
open scoped BigOperators

noncomputable section

/-- The standard embedding of an element of Z[ω,i]. -/
def value (a b c d : ℤ) : ℂ :=
  ⟨(2 * (a : ℝ) - b - Real.sqrt 3 * d) / 2,
   (Real.sqrt 3 * b + 2 * c - d) / 2⟩

/-- The second embedding fixes ω and sends i to -i. -/
def otherValue (a b c d : ℤ) : ℂ := value a b (-c) (-d)

def omega : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem value_eq (a b c d : ℤ) :
    value a b c d = (a : ℂ) + (b : ℂ) * omega +
      Complex.I * ((c : ℂ) + (d : ℂ) * omega) := by
  apply Complex.ext <;> simp [value, omega] <;> ring

private theorem sqrt_three_irrational : Irrational (Real.sqrt 3) := by
  simpa using (show Nat.Prime 3 by decide).irrational_sqrt

/-- Integer coordinates are independent in this complex embedding. -/
theorem value_eq_zero_iff (a b c d : ℤ) :
    value a b c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  constructor
  · intro hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [value, Complex.zero_re, Complex.zero_im] at hr hi
    have hd : d = 0 := by
      by_contra hd
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      apply sqrt_three_irrational.ne_rational (2*a-b) d
      apply (eq_div_iff hdR).2
      push_cast
      linarith
    have hb : b = 0 := by
      by_contra hb
      have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      apply sqrt_three_irrational.ne_rational (d-2*c) b
      apply (eq_div_iff hbR).2
      push_cast
      linarith
    have ha : a = 0 := by
      subst b
      subst d
      simp only [Int.cast_zero, mul_zero, sub_zero] at hr
      exact_mod_cast (show (a : ℝ) = 0 by linarith)
    have hc : c = 0 := by
      subst b
      subst d
      simp only [Int.cast_zero, mul_zero, zero_add, sub_zero] at hi
      exact_mod_cast (show (c : ℝ) = 0 by linarith)
    exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    apply Complex.ext <;> simp [value]

theorem otherValue_ne_zero {a b c d : ℤ} (hz : value a b c d ≠ 0) :
    otherValue a b c d ≠ 0 := by
  intro h
  obtain ⟨ha, hb, hc, hd⟩ := (value_eq_zero_iff a b (-c) (-d)).1 h
  apply hz
  exact (value_eq_zero_iff a b c d).2 ⟨ha, hb, neg_eq_zero.mp hc, neg_eq_zero.mp hd⟩

/-- Integer field norm, written without an unverified algebraic-number interface. -/
def integerNorm (a b c d : ℤ) : ℤ :=
  (a*a-a*b+b*b+c*c-c*d+d*d)^2 - 3*(b*c-a*d)^2

theorem normSq_value (a b c d : ℤ) :
    Complex.normSq (value a b c d) =
      ((a*a-a*b+b*b+c*c-c*d+d*d : ℤ) : ℝ) +
      Real.sqrt 3 * ((b*c-a*d : ℤ) : ℝ) := by
  simp only [value, Complex.normSq_mk]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The norm product is exactly an integer, not a floating-point estimate. -/
theorem norm_product (a b c d : ℤ) :
    Complex.normSq (value a b c d) * Complex.normSq (otherValue a b c d) =
      (integerNorm a b c d : ℝ) := by
  rw [otherValue, normSq_value, normSq_value]
  simp only [integerNorm]
  push_cast
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- A nonzero numerator has positive integral field norm. -/
theorem integerNorm_ge_one {a b c d : ℤ} (hz : value a b c d ≠ 0) :
    1 ≤ integerNorm a b c d := by
  have hpos : (0 : ℝ) < (integerNorm a b c d : ℝ) := by
    rw [← norm_product]
    exact mul_pos (Complex.normSq_pos.mpr hz)
      (Complex.normSq_pos.mpr (otherValue_ne_zero hz))
  have hZ : (0 : ℤ) < integerNorm a b c d := by exact_mod_cast hpos
  omega

/-- Quantitative arithmetic separation for a nonzero twelfth-root numerator. -/
theorem numerator_normSq_lower {a b c d : ℤ}
    (hz : value a b c d ≠ 0)
    (hother : Complex.normSq (otherValue a b c d) ≤ 729) :
    (1 : ℝ) / 729 ≤ Complex.normSq (value a b c d) := by
  have hn : (1 : ℝ) ≤ (integerNorm a b c d : ℝ) := by
    exact_mod_cast integerNorm_ge_one hz
  rw [← norm_product] at hn
  have h0 := Complex.normSq_nonneg (value a b c d)
  have hmul := mul_le_mul_of_nonneg_left hother h0
  nlinarith

/-- The needed conjugate bound follows for any 27 unit summands. -/
theorem normSq_sum_twenty_seven (u : Fin 27 → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    Complex.normSq (∑ i, u i) ≤ 729 := by
  have hn : ‖∑ i, u i‖ ≤ 27 := by
    calc
      ‖∑ i, u i‖ ≤ ∑ i, ‖u i‖ := norm_sum_le _ _
      _ = 27 := by simp [hu]
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (∑ i, u i)]

/-- A normalized nonzero Weyl numerator with 27 unit conjugate terms
has the exact lower bound used in the paper. -/
theorem normalized_expectation_lower {a b c d : ℤ}
    (hz : value a b c d ≠ 0) (u : Fin 27 → ℂ)
    (hu : ∀ i, ‖u i‖ = 1)
    (hother : otherValue a b c d = ∑ i, u i) :
    (1 : ℝ) / 531441 ≤ Complex.normSq (value a b c d / 27) := by
  have hh : Complex.normSq (otherValue a b c d) ≤ 729 := by
    rw [hother]
    exact normSq_sum_twenty_seven u hu
  have hn := numerator_normSq_lower hz hh
  rw [Complex.normSq_div]
  norm_num
  linarith

/-- Weyl Parseval includes the two distinct nonidentity labels of a ternary ray.
This lemma isolates the finite-sum step; identification with a physical
marginal purity is not silently assumed. -/
theorem two_ray_defect_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) {i j : ι} (hij : i ≠ j)
    (hi : (1 : ℝ) / 531441 ≤ f i) (hj : (1 : ℝ) / 531441 ≤ f j) :
    (2 : ℝ) / 531441 ≤ ∑ k, f k := by
  have hs : f i + f j ≤ ∑ k, f k := by
    have hsub : ({i,j} : Finset ι) ⊆ univ := subset_univ _
    have h := sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => h0 a)
    simpa [hij] using h
  linarith

/-- Every twelfth-root exponent has a ternary/quaternary factorization. -/
theorem exponent_factorization :
    ∀ n : Fin 12, ∃ f : Fin 3, ∃ h : Fin 4,
      (4 * f.val + 3 * h.val) % 12 = n.val := by decide

end

end AME113Results.TwelfthRootNorm
