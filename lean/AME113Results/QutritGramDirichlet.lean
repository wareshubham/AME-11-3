import AME113Results.ParentGramTensor

/-!
# Weighted qutrit commutator energy from the actual Gram tensor

The balanced input-index symmetry computes the fourth-order contraction
directly. Thus the weighted Dirichlet identity is proved on concrete matrices,
without assuming an operator-space energy formula.
-/

namespace AME113Results.QutritGramDirichlet

open QutritHermitianCoordinates Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

set_option maxHeartbeats 1000000

def commutator (X Y : QMat) : QMat := X*Y-Y*X

def commutatorEnergy (X Y : QMat) : ℝ :=
  (Matrix.trace ((commutator X Y)ᴴ*commutator X Y)).re

theorem commutatorEnergy_nonneg (X Y : QMat) : 0 ≤ commutatorEnergy X Y :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self (commutator X Y)).trace_nonneg).1

theorem commutatorEnergy_symm (X Y : QMat) : commutatorEnergy X Y = commutatorEnergy Y X := by
  have he : commutator Y X = -commutator X Y := by unfold commutator; abel
  simp [commutatorEnergy, he]

@[simp] theorem commutatorEnergy_self (X : QMat) : commutatorEnergy X X = 0 := by
  simp [commutatorEnergy, commutator]

/-- The exact Hermitian commutator trace, with no projection assumption. -/
theorem hermitian_commutator_trace (X Y : QMat) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    Matrix.trace ((commutator X Y)ᴴ*commutator X Y) =
      2*(Matrix.trace (X*X*(Y*Y))-Matrix.trace (X*Y*X*Y)) := by
  have hp : (Y*X-X*Y)*(X*Y-Y*X) =
      Y*X*X*Y - Y*X*Y*X - X*Y*X*Y + X*Y*Y*X := by noncomm_ring
  have h1 : Matrix.trace (Y*X*X*Y) = Matrix.trace (X*X*(Y*Y)) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Y (X*X*Y)
  have h2 : Matrix.trace (X*Y*Y*X) = Matrix.trace (X*X*(Y*Y)) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (X*Y*Y) X
  have h3 : Matrix.trace (Y*X*Y*X) = Matrix.trace (X*Y*X*Y) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Y (X*Y*X)
  simp only [commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX.eq, hY.eq]
  rw [hp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h1, h2, h3]
  ring

variable {ι : Type*} [Fintype ι]

/-- Gram reconstructed from an actual weighted family of Hermitian matrices. -/
def weightedGram (w : ι → ℝ) (X : ι → QMat) : SuperMat :=
  fun p q => ∑ k, (w k : ℂ)*X k p.1 p.2*star (X k q.1 q.2)

theorem weightedGram_apply (w : ι → ℝ) (X : ι → QMat)
    (hX : ∀ k, (X k).IsHermitian) (a b c d : Fin 3) :
    weightedGram w X (a,b) (c,d) = ∑ k, (w k : ℂ)*X k a b*X k d c := by
  unfold weightedGram
  apply sum_congr rfl
  intro k _
  rw [show star (X k c d) = X k d c from congrFun (congrFun (hX k).eq d) c]

/-- The input contraction of a reconstructed Gram is the weighted matrix square sum. -/
theorem weighted_square_contraction (w : ι → ℝ) (X : ι → QMat)
    (hX : ∀ k, (X k).IsHermitian) (a b : Fin 3) :
    (∑ k, (w k : ℂ) • (X k*X k)) a b = ∑ c, weightedGram w X (a,c) (b,c) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    weightedGram_apply w X hX, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro k _
  ring

/-- A useful four-index expansion with the indices in their cyclic order. -/
theorem trace_four (A B C D : QMat) :
    Matrix.trace (A*B*C*D) = ∑ a, ∑ b, ∑ c, ∑ d, A a b*B b c*C c d*D d a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, sum_mul]
  apply sum_congr rfl
  intro a _
  let e : Fin 3 × Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 × Fin 3 := {
    toFun p := (p.2.2,p.2.1,p.1)
    invFun p := (p.2.2,p.2.1,p.1)
    left_inv _ := rfl
    right_inv _ := rfl }
  have he := Fintype.sum_equiv e
    (fun p => A a p.2.2*B p.2.2 p.2.1*C p.2.1 p.1*D p.1 a)
    (fun p => A a p.1*B p.1 p.2.1*C p.2.1 p.2.2*D p.2.2 a)
    (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using he

/-- The weighted fourth trace is exactly the tensor contraction of its Gram. -/
theorem weighted_four_contraction (w : ι → ℝ) (X : ι → QMat)
    (hX : ∀ k, (X k).IsHermitian) :
    (∑ k, ∑ l, (w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X l*X k*X l)) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        weightedGram w X (a,b) (d,c)*weightedGram w X (b,c) (a,d) := by
  simp only [trace_four, mul_sum]
  have he := Fintype.sum_equiv (Equiv.prodComm (ι × ι) (Fin 3 × Fin 3 × Fin 3 × Fin 3))
    (fun p => (w p.1.1 : ℂ)*(w p.1.2 : ℂ)*
      (X p.1.1 p.2.1 p.2.2.1*X p.1.2 p.2.2.1 p.2.2.2.1*
       X p.1.1 p.2.2.2.1 p.2.2.2.2*X p.1.2 p.2.2.2.2 p.2.1))
    (fun p => (w p.2.1 : ℂ)*(w p.2.2 : ℂ)*
      (X p.2.1 p.1.1 p.1.2.1*X p.2.2 p.1.2.1 p.1.2.2.1*
       X p.2.1 p.1.2.2.1 p.1.2.2.2*X p.2.2 p.1.2.2.2 p.1.1))
    (fun _ => rfl)
  simp only [Fintype.sum_prod_type] at he
  rw [he]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  rw [weightedGram_apply w X hX, weightedGram_apply w X hX]
  simp only [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

/-- Balanced index symmetry turns that contraction into the second trace moment. -/
theorem weighted_alternating_trace (w : ι → ℝ) (X : ι → QMat)
    (hX : ∀ k, (X k).IsHermitian)
    (hsym : ∀ a b c d, weightedGram w X (a,b) (c,d) = weightedGram w X (a,c) (b,d)) :
    (∑ k, ∑ l, (w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X l*X k*X l)) =
      Matrix.trace (weightedGram w X * weightedGram w X) := by
  rw [weighted_four_contraction w X hX]
  have ht : Matrix.trace (weightedGram w X * weightedGram w X) =
      ∑ a, ∑ d, ∑ b, ∑ c, weightedGram w X (a,d) (b,c)*weightedGram w X (b,c) (a,d) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [ht]
  have hc : (∑ a, ∑ b, ∑ c, ∑ d,
      weightedGram w X (a,b) (d,c)*weightedGram w X (b,c) (a,d)) =
      ∑ a, ∑ b, ∑ c, ∑ d,
      weightedGram w X (a,d) (b,c)*weightedGram w X (b,c) (a,d) := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    rw [hsym a b d c]
  rw [hc]
  let e : Fin 3 × Fin 3 × Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 × Fin 3 × Fin 3 := {
    toFun p := (p.1,p.2.2.2,p.2.1,p.2.2.1)
    invFun p := (p.1,p.2.2.1,p.2.2.2,p.2.1)
    left_inv _ := rfl
    right_inv _ := rfl }
  have he := Fintype.sum_equiv e
    (fun p => weightedGram w X (p.1,p.2.2.2) (p.2.1,p.2.2.1)*
      weightedGram w X (p.2.1,p.2.2.1) (p.1,p.2.2.2))
    (fun p => weightedGram w X (p.1,p.2.1) (p.2.2.1,p.2.2.2)*
      weightedGram w X (p.2.2.1,p.2.2.2) (p.1,p.2.1))
    (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using he

/-- Squared Gram-square products contract to the identity trace. -/
theorem weighted_square_trace (w : ι → ℝ) (X : ι → QMat)
    (hX : ∀ k, (X k).IsHermitian)
    (hcontraction : ∀ a b, ∑ c, weightedGram w X (a,c) (b,c) = (1 : QMat) a b) :
    (∑ k, ∑ l, (w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X k*(X l*X l))) = 3 := by
  have hs : (∑ k, (w k : ℂ) • (X k*X k)) = (1 : QMat) := by
    ext a b
    rw [weighted_square_contraction w X hX, hcontraction]
  have he : Matrix.trace ((∑ k, (w k : ℂ) • (X k*X k)) *
      (∑ l, (w l : ℂ) • (X l*X l))) =
      ∑ k, ∑ l, (w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X k*(X l*X l)) := by
    simp only [Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  rw [← he, hs, Matrix.one_mul, Matrix.trace_one]
  norm_num

/-- Exact weighted commutator identity from actual balanced Gram contractions. -/
theorem weighted_commutator_identity (w : ι → ℝ) (X : ι → QMat)
    (hX : ∀ k, (X k).IsHermitian)
    (hcontraction : ∀ a b, ∑ c, weightedGram w X (a,c) (b,c) = (1 : QMat) a b)
    (hsym : ∀ a b c d, weightedGram w X (a,b) (c,d) = weightedGram w X (a,c) (b,d)) :
    (∑ k, ∑ l, w k*w l*commutatorEnergy (X k) (X l)) =
      2*(3-(Matrix.trace (weightedGram w X*weightedGram w X)).re) := by
  have hc : (∑ k, ∑ l, (w k : ℂ)*(w l : ℂ)*
      Matrix.trace ((commutator (X k) (X l))ᴴ*commutator (X k) (X l))) =
      2*(3-Matrix.trace (weightedGram w X*weightedGram w X)) := by
    simp_rw [hermitian_commutator_trace _ _ (hX _) (hX _)]
    calc
      _ = ∑ k, ∑ l,
          (2*((w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X k*(X l*X l))) -
          2*((w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X l*X k*X l))) := by
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro l _
        ring
      _ = 2*((∑ k, ∑ l, (w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X k*(X l*X l))) -
          (∑ k, ∑ l, (w k : ℂ)*(w l : ℂ)*Matrix.trace (X k*X l*X k*X l))) := by
        simp only [sum_sub_distrib, ← mul_sum]
        ring
      _ = _ := by rw [weighted_square_trace w X hX hcontraction, weighted_alternating_trace w X hX hsym]
  have hr := congrArg Complex.re hc
  simpa [commutatorEnergy, Complex.mul_re, Complex.mul_im] using hr

end
end AME113Results.QutritGramDirichlet
