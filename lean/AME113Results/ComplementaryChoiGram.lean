import AME113Results.SharedSiteTrace
import AME113Results.SharedQutritAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Equality of the actual complementary qutrit Choi Grams

The Choi matrices are the two reduced states of one pure tripartite amplitude
array.  Their Gram equality in input dimension three is proved by contraction
of an alternating four-index tensor.  Thus neither equality of the Grams nor
an equality of their spectra is an additional assumption.
-/

namespace AME113Results.ComplementaryChoiGram

open Finset SharedSiteTrace
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- A matrix block of the unnormalized Choi matrix. -/
def block (A : Matrix (I × J) (I × J) ℂ) (a b : I) : Matrix J J ℂ :=
  fun j k => A (a,j) (b,k)

/-- Tracing the input factor of a Choi matrix. -/
def traceInput (A : Matrix (I × J) (I × J) ℂ) : Matrix J J ℂ :=
  fun j k => ∑ a, A (a,j) (a,k)

/-- The Gram coefficients before the harmless normalization factor.
For a Hermitian Choi matrix these are the Hilbert--Schmidt Gram coefficients
of its matrix-unit outputs. -/
def gram (A : Matrix (I × J) (I × J) ℂ) (a b c d : I) : ℂ :=
  Matrix.trace (block A b a * block A c d)

/-- The same Gram as a matrix on the nine matrix-unit coordinates. -/
def gramMatrix (A : Matrix (I × J) (I × J) ℂ) : Matrix (I × I) (I × I) ℂ :=
  fun x y => gram A x.1 x.2 y.1 y.2

/-- Vectorized matrix-unit output blocks. -/
def realign (A : Matrix (I × J) (I × J) ℂ) : Matrix (J × J) (I × I) ℂ :=
  fun x y => A (y.1,x.1) (y.2,x.2)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem gramMatrix_eq_gram (A : Matrix (I × J) (I × J) ℂ) (hA : Aᴴ = A) :
    gramMatrix A = (realign A)ᴴ * realign A := by
  have hs (x y : I × J) : star (A x y) = A y x :=
    congrFun (congrFun hA y) x
  ext x y
  simp only [gramMatrix, gram, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    block, Matrix.conjTranspose_apply, realign, Fintype.sum_prod_type, hs]
  exact sum_comm

omit [DecidableEq I] [DecidableEq J] in
theorem gramMatrix_posSemidef (A : Matrix (I × J) (I × J) ℂ) (hA : Aᴴ = A) :
    (gramMatrix A).PosSemidef := by
  rw [gramMatrix_eq_gram A hA]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq I] [DecidableEq J] in
theorem trace_gramMatrix (A : Matrix (I × J) (I × J) ℂ) :
    Matrix.trace (gramMatrix A) = Matrix.trace (A*A) := by
  simp only [Matrix.trace, Matrix.diag, gramMatrix, gram, Matrix.mul_apply,
    block, Fintype.sum_prod_type]
  let e : ((I × I) × J × J) ≃ ((I × J) × I × J) := {
    toFun p := ((p.1.2,p.2.1),p.1.1,p.2.2)
    invFun p := ((p.2.1,p.1.1),p.1.2,p.2.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Fintype.sum_equiv e
    (fun p : (I × I) × J × J => A (p.1.2,p.2.1) (p.1.1,p.2.2) *
      A (p.1.1,p.2.2) (p.1.2,p.2.1))
    (fun p : (I × J) × I × J => A p.1 (p.2.1,p.2.2) * A (p.2.1,p.2.2) p.1)
    (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

omit [DecidableEq I] [DecidableEq J] in
theorem trace_traceOuter (A : Matrix (I × J) (I × J) ℂ) :
    Matrix.trace (traceOuter A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, traceOuter, Fintype.sum_prod_type]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem gram_pair_reverse (A : Matrix (I × J) (I × J) ℂ) (a b c d : I) :
    gram A a b c d = gram A d c b a := Matrix.trace_mul_comm _ _

omit [DecidableEq I] in
theorem gram_input_contraction (A : Matrix (I × J) (I × J) ℂ)
    (s : ℂ) (hA : traceInput A = s • 1) (a b : I) :
    ∑ c, gram A a b c c = s * traceOuter A b a := by
  have hm : (∑ c, block A c c) = traceInput A := by
    ext j k
    simp [block, traceInput, Matrix.sum_apply]
  calc
    ∑ c, gram A a b c c = Matrix.trace (block A b a * ∑ c, block A c c) := by
      simp only [gram, Matrix.mul_sum, Matrix.trace_sum]
    _ = s * traceOuter A b a := by
      rw [hm, hA, Matrix.mul_smul, mul_one, Matrix.trace_smul]
      rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
/-- Pure-state tensor contraction exchanges the two complementary Grams. -/
theorem pure_gram_exchange (ψ : I × J × K → ℂ) (a b c d : I) :
    gram (rightMarginal ψ) a b c d = gram (leftMarginal ψ) d b c a := by
  simp only [gram, Matrix.trace, Matrix.diag, Matrix.mul_apply, block,
    leftMarginal, rightMarginal, sum_mul, mul_sum]
  let e : ((K × K) × J × J) ≃ ((J × J) × K × K) :=
    (Equiv.prodComm (K × K) (J × J)).trans
      (Equiv.prodCongr (Equiv.prodComm J J) (Equiv.prodComm K K))
  have h := Fintype.sum_equiv e
    (fun p : (K × K) × J × J =>
      ψ (b,p.2.2,p.1.1) * star (ψ (a,p.2.2,p.1.2)) *
        (ψ (c,p.2.1,p.1.2) * star (ψ (d,p.2.1,p.1.1))))
    (fun p : (J × J) × K × K =>
      ψ (b,p.1.1,p.2.2) * star (ψ (d,p.1.2,p.2.2)) *
        (ψ (c,p.1.2,p.2.1) * star (ψ (a,p.1.1,p.2.1))))
    (by
      intro p
      change ψ (b,p.2.2,p.1.1) * star (ψ (a,p.2.2,p.1.2)) *
          (ψ (c,p.2.1,p.1.2) * star (ψ (d,p.2.1,p.1.1))) =
        ψ (b,p.2.2,p.1.1) * star (ψ (d,p.2.1,p.1.1)) *
          (ψ (c,p.2.1,p.1.2) * star (ψ (a,p.2.2,p.1.2)))
      ring)
  simpa only [Fintype.sum_prod_type] using h

/-- In dimension three an alternating two-pair tensor is determined by its
one-index contraction.  This is the exact finite-dimensional fact used by
the complementary-channel argument. -/
theorem qutrit_alternating_contraction
    (D : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (hAD : ∀ a b c d, D a b c d = -D d b c a)
    (hBC : ∀ a b c d, D a b c d = -D a c b d)
    (htr : ∀ a b, ∑ c, D a b c c = 0) : ∀ a b c d, D a b c d = 0 := by
  have hAA (a b c) : D a b c a = 0 := by
    linear_combination (hAD a b c a) / 2
  have hBB (a b d) : D a b b d = 0 := by
    linear_combination (hBC a b b d) / 2
  have hrev (a b c d) : D a b c d = D d c b a := by
    rw [hAD a b c d, hBC d b c a, neg_neg]
  have ht (a b) : D a b 0 0 + D a b 1 1 + D a b 2 2 = 0 := by
    simpa only [Fin.sum_univ_three] using htr a b
  have h01 : D 0 1 2 2 = 0 := by
    simpa only [hAA, hBB, zero_add, add_zero] using ht 0 1
  have h02 : D 0 2 1 1 = 0 := by
    simpa only [hAA, hBB, zero_add, add_zero] using ht 0 2
  have h10 : D 1 0 2 2 = 0 := by
    simpa only [hAA, hBB, zero_add, add_zero] using ht 1 0
  have h12 : D 1 2 0 0 = 0 := by
    simpa only [hAA, hBB, zero_add, add_zero] using ht 1 2
  have h20 : D 2 0 1 1 = 0 := by
    simpa only [hAA, hBB, zero_add, add_zero] using ht 2 0
  have h21 : D 2 1 0 0 = 0 := by
    simpa only [hAA, hBB, zero_add, add_zero] using ht 2 1
  have hd01 : D 0 0 1 1 = 0 := by
    have ht0 := ht 0 0
    have ht1 := ht 1 1
    have ht2 := ht 2 2
    simp only [hAA, zero_add, add_zero] at ht0 ht1 ht2
    rw [hrev 1 1 0 0] at ht1
    rw [hrev 2 2 0 0, hrev 2 2 1 1] at ht2
    linear_combination (ht0 + ht1 - ht2) / 2
  have hd02 : D 0 0 2 2 = 0 := by
    simpa only [hAA, hd01, zero_add] using ht 0 0
  have hd12 : D 1 1 2 2 = 0 := by
    have h := ht 1 1
    rw [hrev 1 1 0 0, hd01] at h
    simpa only [hAA, zero_add] using h
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact hAA 0 0 0
  · exact hBB 0 0 1
  · exact hBB 0 0 2
  · exact hAA 0 0 1
  · exact hd01
  · change D 0 0 1 2 = 0
    rw [hrev 0 0 1 2, h21]
  · exact hAA 0 0 2
  · change D 0 0 2 1 = 0
    rw [hrev 0 0 2 1, h12]
  · exact hd02
  · exact hAA 0 1 0
  · change D 0 1 0 1 = 0
    rw [hBC 0 1 0 1, hd01, neg_zero]
  · change D 0 1 0 2 = 0
    rw [hAD 0 1 0 2, h21, neg_zero]
  · exact hAA 0 1 1
  · exact hBB 0 1 1
  · exact hBB 0 1 2
  · exact hAA 0 1 2
  · change D 0 1 2 1 = 0
    rw [hBC 0 1 2 1, h02, neg_zero]
  · exact h01
  · exact hAA 0 2 0
  · change D 0 2 0 1 = 0
    rw [hAD 0 2 0 1, h12, neg_zero]
  · change D 0 2 0 2 = 0
    rw [hBC 0 2 0 2, hd02, neg_zero]
  · exact hAA 0 2 1
  · exact h02
  · change D 0 2 1 2 = 0
    rw [hBC 0 2 1 2, h01, neg_zero]
  · exact hAA 0 2 2
  · exact hBB 0 2 1
  · exact hBB 0 2 2
  · exact hBB 1 0 0
  · exact hAA 1 0 0
  · exact hBB 1 0 2
  · change D 1 0 1 0 = 0
    rw [hAD 1 0 1 0, hd01, neg_zero]
  · exact hAA 1 0 1
  · change D 1 0 1 2 = 0
    rw [hAD 1 0 1 2, h20, neg_zero]
  · change D 1 0 2 0 = 0
    rw [hBC 1 0 2 0, h12, neg_zero]
  · exact hAA 1 0 2
  · exact h10
  · change D 1 1 0 0 = 0
    rw [hrev 1 1 0 0, hd01]
  · exact hAA 1 1 0
  · change D 1 1 0 2 = 0
    rw [hrev 1 1 0 2, h20]
  · exact hBB 1 1 0
  · exact hAA 1 1 1
  · exact hBB 1 1 2
  · change D 1 1 2 0 = 0
    rw [hrev 1 1 2 0, h02]
  · exact hAA 1 1 2
  · exact hd12
  · exact h12
  · exact hAA 1 2 0
  · change D 1 2 0 2 = 0
    rw [hBC 1 2 0 2, h10, neg_zero]
  · change D 1 2 1 0 = 0
    rw [hAD 1 2 1 0, h02, neg_zero]
  · exact hAA 1 2 1
  · change D 1 2 1 2 = 0
    rw [hBC 1 2 1 2, hd12, neg_zero]
  · exact hBB 1 2 0
  · exact hAA 1 2 2
  · exact hBB 1 2 2
  · exact hBB 2 0 0
  · exact hBB 2 0 1
  · exact hAA 2 0 0
  · change D 2 0 1 0 = 0
    rw [hBC 2 0 1 0, h21, neg_zero]
  · exact h20
  · exact hAA 2 0 1
  · change D 2 0 2 0 = 0
    rw [hAD 2 0 2 0, hd02, neg_zero]
  · change D 2 0 2 1 = 0
    rw [hAD 2 0 2 1, h10, neg_zero]
  · exact hAA 2 0 2
  · exact h21
  · change D 2 1 0 1 = 0
    rw [hBC 2 1 0 1, h20, neg_zero]
  · exact hAA 2 1 0
  · exact hBB 2 1 0
  · exact hBB 2 1 1
  · exact hAA 2 1 1
  · change D 2 1 2 0 = 0
    rw [hAD 2 1 2 0, h01, neg_zero]
  · change D 2 1 2 1 = 0
    rw [hAD 2 1 2 1, hd12, neg_zero]
  · exact hAA 2 1 2
  · change D 2 2 0 0 = 0
    rw [hrev 2 2 0 0, hd02]
  · change D 2 2 0 1 = 0
    rw [hrev 2 2 0 1, h10]
  · exact hAA 2 2 0
  · change D 2 2 1 0 = 0
    rw [hrev 2 2 1 0, h01]
  · change D 2 2 1 1 = 0
    rw [hrev 2 2 1 1, hd12]
  · exact hAA 2 2 1
  · exact hBB 2 2 0
  · exact hBB 2 2 1
  · exact hAA 2 2 2

/-- The two actual complementary Choi Grams coincide whenever the two outer
marginals are scalar identities with the same scalar. -/
theorem balanced_complementary_gram
    (ψ : Fin 3 × J × K → ℂ) (s : ℂ)
    (hJ : traceInput (leftMarginal ψ) = s • 1)
    (hK : traceInput (rightMarginal ψ) = s • 1) :
    gram (leftMarginal ψ) = gram (rightMarginal ψ) := by
  let D := fun a b c d => gram (leftMarginal ψ) a b c d - gram (rightMarginal ψ) a b c d
  have hAD (a b c d) : D a b c d = -D d b c a := by
    simp only [D, pure_gram_exchange]
    ring
  have hBC (a b c d) : D a b c d = -D a c b d := by
    simp only [D, pure_gram_exchange]
    rw [gram_pair_reverse _ a c b d, gram_pair_reverse _ d c b a]
    ring
  have htr (a b) : ∑ c, D a b c c = 0 := by
    simp only [D, sum_sub_distrib, gram_input_contraction _ s hJ,
      gram_input_contraction _ s hK, traceOuter_leftMarginal,
      traceOuter_rightMarginal, sub_self]
  funext a b c d
  exact sub_eq_zero.mp (qutrit_alternating_contraction D hAD hBC htr a b c d)

end
end AME113Results.ComplementaryChoiGram
