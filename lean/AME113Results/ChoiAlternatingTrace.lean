import AME113Results.ComplementaryChoiGram

/-!
# Alternating overlap moment from complementary Choi Grams

This is a contraction of the actual lifted matrices.  The qutrit-specific
input enters only through the already proved complementary Gram equality.
-/

namespace AME113Results.ChoiAlternatingTrace

open Finset SharedSiteTrace ComplementaryChoiGram
open scoped BigOperators Matrix

noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq I] in
theorem liftLeft_mul_liftRight_apply
    (A : Matrix (I × J) (I × J) ℂ) (B : Matrix (I × K) (I × K) ℂ)
    (x y : I × J × K) :
    (liftLeft (K := K) A * liftRight (J := J) B) x y =
      ∑ b, A (x.1,x.2.1) (b,y.2.1) * B (b,x.2.2) (y.1,y.2.2) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftLeft, liftRight,
    ite_mul, mul_ite, mul_zero, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, if_true]

omit [DecidableEq I] in
/-- The alternating trace pairs the two physical matrix-unit block Grams. -/
theorem trace_alternating
    (A : Matrix (I × J) (I × J) ℂ) (B : Matrix (I × K) (I × K) ℂ) :
    Matrix.trace (liftLeft (K := K) A * liftRight (J := J) B *
      liftLeft (K := K) A * liftRight (J := J) B) =
      ∑ a, ∑ b, ∑ c, ∑ d, gram A b a c d * gram B c b d a := by
  rw [Matrix.mul_assoc (liftLeft A * liftRight B)]
  change (∑ x, ∑ y,
    (liftLeft (K := K) A * liftRight (J := J) B) x y *
    (liftLeft (K := K) A * liftRight (J := J) B) y x) = _
  simp_rw [liftLeft_mul_liftRight_apply]
  simp only [Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [gram, Matrix.trace, Matrix.diag, Matrix.mul_apply, block]
  simp only [sum_mul]
  simp only [mul_sum]
  let e : ((I × J × K) × (I × J × K) × I × I) ≃
      ((I × I × I × I) × (J × J) × K × K) := {
    toFun p := ((p.1.1,p.2.2.1,p.2.1.1,p.2.2.2),
      (p.1.2.1,p.2.1.2.1),p.1.2.2,p.2.1.2.2)
    invFun p := ((p.1.1,p.2.1.1,p.2.2.1),
      (p.1.2.2.1,p.2.1.2,p.2.2.2),p.1.2.1,p.1.2.2.2)
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Fintype.sum_equiv e
    (fun p : (I × J × K) × (I × J × K) × I × I =>
      (A (p.1.1,p.1.2.1) (p.2.2.1,p.2.1.2.1) *
        B (p.2.2.1,p.1.2.2) (p.2.1.1,p.2.1.2.2)) *
      (A (p.2.1.1,p.2.1.2.1) (p.2.2.2,p.1.2.1) *
        B (p.2.2.2,p.2.1.2.2) (p.1.1,p.1.2.2)))
    (fun p : (I × I × I × I) × (J × J) × K × K =>
      (A (p.1.1,p.2.1.1) (p.1.2.1,p.2.1.2) *
        A (p.1.2.2.1,p.2.1.2) (p.1.2.2.2,p.2.1.1)) *
      (B (p.1.2.1,p.2.2.1) (p.1.2.2.1,p.2.2.2) *
        B (p.1.2.2.2,p.2.2.2) (p.1.1,p.2.2.1)))
    (by
      intro p
      change (A (p.1.1,p.1.2.1) (p.2.2.1,p.2.1.2.1) *
        B (p.2.2.1,p.1.2.2) (p.2.1.1,p.2.1.2.2)) *
        (A (p.2.1.1,p.2.1.2.1) (p.2.2.2,p.1.2.1) *
        B (p.2.2.2,p.2.1.2.2) (p.1.1,p.1.2.2)) =
        (A (p.1.1,p.1.2.1) (p.2.2.1,p.2.1.2.1) *
        A (p.2.1.1,p.2.1.2.1) (p.2.2.2,p.1.2.1)) *
        (B (p.2.2.1,p.1.2.2) (p.2.1.1,p.2.1.2.2) *
        B (p.2.2.2,p.2.1.2.2) (p.1.1,p.1.2.2))
      ring)
  simpa only [Fintype.sum_prod_type] using h

/-- For balanced pure qutrit tripartitions, the second alternating moment is
the trace of the square of the common, actual Choi Gram. -/
theorem balanced_alternating_trace
    (ψ : Fin 3 × J × K → ℂ) (s : ℂ)
    (hJ : traceInput (leftMarginal ψ) = s • 1)
    (hK : traceInput (rightMarginal ψ) = s • 1) :
    Matrix.trace (liftLeft (K := K) (leftMarginal ψ) * liftRight (J := J) (rightMarginal ψ) *
      liftLeft (K := K) (leftMarginal ψ) * liftRight (J := J) (rightMarginal ψ)) =
      Matrix.trace (gramMatrix (leftMarginal ψ) * gramMatrix (leftMarginal ψ)) := by
  have hG := balanced_complementary_gram ψ s hJ hK
  have hs (a b c d : Fin 3) :
      gram (leftMarginal ψ) a b c d = gram (leftMarginal ψ) a c b d := by
    calc
      _ = gram (leftMarginal ψ) d c b a := gram_pair_reverse _ _ _ _ _
      _ = gram (rightMarginal ψ) d c b a := congrFun (congrFun (congrFun (congrFun hG d) c) b) a
      _ = _ := pure_gram_exchange _ _ _ _ _
  rw [trace_alternating]
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ d,
        gram (leftMarginal ψ) b a c d * gram (leftMarginal ψ) c d b a := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro d _
      rw [← hG, hs c b d a]
    _ = _ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, gramMatrix,
        Fintype.sum_prod_type]
      exact sum_comm

end
end AME113Results.ChoiAlternatingTrace
