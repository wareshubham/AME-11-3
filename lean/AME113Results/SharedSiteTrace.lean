import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Traces of operators with one shared tensor factor

This elementary tensor contraction is used to calculate the first moment of
two overlapping parent projections from their actual one-site marginal.
-/

namespace AME113Results.SharedSiteTrace

open Finset
open scoped BigOperators Matrix

noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

def liftLeft (A : Matrix (I × J) (I × J) ℂ) :
    Matrix (I × J × K) (I × J × K) ℂ :=
  fun x y => if x.2.2 = y.2.2 then A (x.1, x.2.1) (y.1, y.2.1) else 0

def liftRight (B : Matrix (I × K) (I × K) ℂ) :
    Matrix (I × J × K) (I × J × K) ℂ :=
  fun x y => if x.2.1 = y.2.1 then B (x.1, x.2.2) (y.1, y.2.2) else 0

def traceOuter (A : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  fun i j => ∑ a : J, A (i,a) (j,a)

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] in
theorem liftLeft_smul (c : ℂ) (A : Matrix (I × J) (I × J) ℂ) :
    liftLeft (K := K) (c • A) = c • liftLeft A := by
  ext x y
  by_cases h : x.2.2 = y.2.2 <;> simp [liftLeft, h]

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem liftRight_smul (c : ℂ) (A : Matrix (I × K) (I × K) ℂ) :
    liftRight (J := J) (c • A) = c • liftRight A := by
  ext x y
  by_cases h : x.2.1 = y.2.1 <;> simp [liftRight, h]


omit [DecidableEq I] in
/-- Tracing the product leaves the Hilbert--Schmidt pairing of the reductions
on the shared factor. -/
theorem trace_liftLeft_mul_liftRight
    (A : Matrix (I × J) (I × J) ℂ) (B : Matrix (I × K) (I × K) ℂ) :
    Matrix.trace (liftLeft (K := K) A * liftRight (J := J) B) =
      Matrix.trace (traceOuter A * traceOuter B) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    liftLeft, liftRight, traceOuter]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, sum_ite_eq', mem_univ,
    if_true]
  simp_rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ j : J, ∑ i' : I, ∑ k : K, A (i,j) (i',j) * B (i',k) (i,k) := by
      apply sum_congr rfl
      intro j _
      exact sum_comm
    _ = _ := sum_comm

/-- Scalar one-site reductions give the physical first moment directly. -/
theorem trace_liftLeft_mul_liftRight_of_scalar
    (A : Matrix (I × J) (I × J) ℂ) (B : Matrix (I × K) (I × K) ℂ)
    (a b : ℂ) (hA : traceOuter A = a • 1) (hB : traceOuter B = b • 1) :
    Matrix.trace (liftLeft (K := K) A * liftRight (J := J) B) =
      Fintype.card I * a * b := by
  rw [trace_liftLeft_mul_liftRight, hA, hB, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, smul_smul, Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul]
  ring

/-- The left marginal of a pure state in three tensor blocks. -/
def leftMarginal (ψ : I × J × K → ℂ) : Matrix (I × J) (I × J) ℂ :=
  fun x y => ∑ k : K, ψ (x.1,x.2,k) * star (ψ (y.1,y.2,k))

def rightMarginal (ψ : I × J × K → ℂ) : Matrix (I × K) (I × K) ℂ :=
  fun x y => ∑ j : J, ψ (x.1,j,x.2) * star (ψ (y.1,j,y.2))

def sharedMarginal (ψ : I × J × K → ℂ) : Matrix I I ℂ :=
  fun i i' => ∑ j : J, ∑ k : K, ψ (i,j,k) * star (ψ (i',j,k))

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem leftMarginal_hermitian (ψ : I × J × K → ℂ) :
    (leftMarginal ψ)ᴴ = leftMarginal ψ := by
  ext x y
  simp [leftMarginal, Matrix.conjTranspose_apply, mul_comm]

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem traceOuter_leftMarginal (ψ : I × J × K → ℂ) :
    traceOuter (leftMarginal ψ) = sharedMarginal ψ := rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem traceOuter_rightMarginal (ψ : I × J × K → ℂ) :
    traceOuter (rightMarginal ψ) = sharedMarginal ψ := by
  ext i i'
  exact sum_comm

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem traceOuter_smul (c : ℂ) (A : Matrix (I × J) (I × J) ℂ) :
    traceOuter (c • A) = c • traceOuter A := by
  ext i i'
  simp [traceOuter, mul_sum]

/-- For qutrit shared factor and outer dimension 243, the lifted marginal
parents have first alternating moment `3^9`. -/
theorem qutrit_parent_first_moment
    (ψ : Fin 3 × J × K → ℂ)
    (hψ : sharedMarginal ψ = (1/3 : ℂ) • 1) :
    Matrix.trace (liftLeft (K := K) ((243 : ℂ) • leftMarginal ψ) *
      liftRight (J := J) ((243 : ℂ) • rightMarginal ψ)) = 19683 := by
  have hL : traceOuter ((243 : ℂ) • leftMarginal ψ) = (81 : ℂ) • 1 := by
    rw [traceOuter_smul, traceOuter_leftMarginal, hψ, smul_smul]
    norm_num
  have hR : traceOuter ((243 : ℂ) • rightMarginal ψ) = (81 : ℂ) • 1 := by
    rw [traceOuter_smul, traceOuter_rightMarginal, hψ, smul_smul]
    norm_num
  rw [trace_liftLeft_mul_liftRight_of_scalar _ _ 81 81 hL hR]
  norm_num

end
end AME113Results.SharedSiteTrace
