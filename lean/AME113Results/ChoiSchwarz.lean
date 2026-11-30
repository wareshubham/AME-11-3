import AME113Results.ComplementaryChoiGram
import Mathlib.Analysis.Matrix.Order

/-!
# Schwarz inequality for an actual Stinespring compression

The positive difference is factored as a matrix adjoint times the same
matrix.  The unitality condition is only the coisometry identity, and is
derived below from a flat outer marginal of the actual amplitude array.
-/

namespace AME113Results.ChoiSchwarz

open Finset SharedSiteTrace ComplementaryChoiGram
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {I J K N : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype N]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq N]

def compress (V : Matrix J N ℂ) (X : Matrix N N ℂ) : Matrix J J ℂ := V*X*Vᴴ

theorem compression_schwarz (V : Matrix J N ℂ) (hV : V*Vᴴ = 1)
    (X : Matrix N N ℂ) :
    (compress V (Xᴴ*X) - (compress V X)ᴴ * compress V X).PosSemidef := by
  let R : Matrix N N ℂ := 1-Vᴴ*V
  have hP : (Vᴴ*V)*(Vᴴ*V) = Vᴴ*V := by
    calc
      _ = Vᴴ*(V*Vᴴ)*V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_one]
  have hRh : Rᴴ = R := by simp [R]
  have hRR : Rᴴ*R = R := by
    rw [hRh]
    dsimp only [R]
    noncomm_ring [hP]
  have hfactor : (R*X*Vᴴ)ᴴ * (R*X*Vᴴ) =
      compress V (Xᴴ*X) - (compress V X)ᴴ * compress V X := by
    calc
      _ = V*Xᴴ*(Rᴴ*R)*X*Vᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by
        rw [hRR]
        simp only [compress, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        dsimp only [R]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [← hfactor]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem compression_trace_schwarz (V : Matrix J N ℂ) (hV : V*Vᴴ = 1)
    (X : Matrix N N ℂ) :
    (Matrix.trace ((compress V X)ᴴ * compress V X)).re ≤
      (Matrix.trace (compress V (Xᴴ*X))).re := by
  have h := (compression_schwarz V hV X).trace_nonneg
  have hr := (Complex.nonneg_iff.mp h).1
  simpa only [Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hr

/-- The Stinespring matrix is made directly from the tripartite amplitudes. -/
def stinespring (ψ : I × J × K → ℂ) (c : ℂ) : Matrix J (I × K) ℂ :=
  fun j x => c * ψ (x.1,j,x.2)

omit [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem stinespring_mul_adjoint (ψ : I × J × K → ℂ) (c : ℂ) :
    stinespring ψ c * (stinespring ψ c)ᴴ =
      (c*star c) • traceInput (leftMarginal ψ) := by
  ext j l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespring,
    Fintype.sum_prod_type, star_mul, traceInput, leftMarginal,
    Matrix.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro k _
  ring

omit [Fintype J] [DecidableEq I] [DecidableEq K] in
/-- Flatness of the actual outer marginal makes the Stinespring matrix a
coisometry, which supplies the hypothesis of the proved Schwarz inequality. -/
theorem stinespring_coisometry (ψ : I × J × K → ℂ) (c s : ℂ)
    (hJ : traceInput (leftMarginal ψ) = s • 1) (hc : c*star c*s = 1) :
    stinespring ψ c * (stinespring ψ c)ᴴ = 1 := by
  rw [stinespring_mul_adjoint, hJ, smul_smul, hc, one_smul]

/-- A matrix on the channel input, tensored with the environment identity. -/
def inputLift (X : Matrix I I ℂ) : Matrix (I × K) (I × K) ℂ :=
  fun x y => if x.2 = y.2 then X x.1 y.1 else 0

omit [DecidableEq I] in
theorem inputLift_mul (X Y : Matrix I I ℂ) :
    inputLift (K := K) (X*Y) = inputLift X * inputLift Y := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, inputLift,
    ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, if_true]

omit [Fintype I] [Fintype K] [DecidableEq I] in
theorem inputLift_adjoint (X : Matrix I I ℂ) :
    inputLift (K := K) Xᴴ = (inputLift X)ᴴ := by
  ext x y
  change (if x.2 = y.2 then star (X y.1 x.1) else 0) =
    star (if y.2 = x.2 then X y.1 x.1 else 0)
  by_cases h : x.2 = y.2
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

omit [DecidableEq I] in
theorem trace_inputLift_mul (X : Matrix I I ℂ) (A : Matrix (I × K) (I × K) ℂ) :
    Matrix.trace (inputLift X * A) = Matrix.trace (X * traceOuter A) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    inputLift, traceOuter, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_comm

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem stinespring_adjoint_inputTrace (ψ : I × J × K → ℂ) (c : ℂ) :
    traceOuter ((stinespring ψ c)ᴴ * stinespring ψ c) =
      (c*star c) • (sharedMarginal ψ)ᵀ := by
  ext a b
  simp only [traceOuter, Matrix.mul_apply, Matrix.conjTranspose_apply,
    stinespring, star_mul, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, sharedMarginal, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

omit [DecidableEq J] in
/-- Trace preservation with its exact dimension factor follows from the
actual shared-site marginal. -/
theorem compression_input_trace (ψ : I × J × K → ℂ) (c t : ℂ)
    (hI : sharedMarginal ψ = t • 1) (X : Matrix I I ℂ) :
    Matrix.trace (compress (stinespring ψ c) (inputLift X)) =
      (c*star c*t) * Matrix.trace X := by
  rw [compress, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, trace_inputLift_mul,
    stinespring_adjoint_inputTrace, hI]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_smul,
    Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul]

/-- The channel action on matrix units, with the actual Choi coefficients. -/
def choiAction (A : Matrix (I × J) (I × J) ℂ) (X : Matrix I I ℂ) : Matrix J J ℂ :=
  fun j l => ∑ a, ∑ b, X a b * A (a,j) (b,l)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem compression_input_eq_action (ψ : I × J × K → ℂ) (c : ℂ)
    (X : Matrix I I ℂ) :
    compress (stinespring ψ c) (inputLift X) =
      (c*star c) • choiAction (leftMarginal ψ) X := by
  ext j l
  simp only [compress, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, stinespring, inputLift, mul_ite, mul_zero,
    star_mul, Matrix.smul_apply, smul_eq_mul, choiAction, leftMarginal]
  simp only [sum_mul]
  simp only [mul_sum]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  let e : (I × K × I) ≃ (I × I × K) := {
    toFun p := (p.2.2,p.1,p.2.1)
    invFun p := (p.2.1,p.2.2,p.1)
    left_inv _ := rfl
    right_inv _ := rfl }
  have h := Fintype.sum_equiv e
    (fun p : I × K × I => (c*ψ (p.2.2,j,p.2.1)*X p.2.2 p.1) *
      (star (ψ (p.1,l,p.2.1))*star c))
    (fun p : I × I × K => c*star c *
      (X p.1 p.2.1*(ψ (p.1,j,p.2.2)*star (ψ (p.2.1,l,p.2.2)))))
    (by
      intro p
      change (c*ψ (p.2.2,j,p.2.1)*X p.2.2 p.1) *
        (star (ψ (p.1,l,p.2.1))*star c) =
        c*star c*(X p.2.2 p.1*(ψ (p.2.2,j,p.2.1)*star (ψ (p.1,l,p.2.1))))
      ring)
  simpa only [Fintype.sum_prod_type] using h

def vectorize (X : Matrix I J ℂ) : I × J → ℂ := fun p => X p.1 p.2

omit [DecidableEq I] [DecidableEq J] in
theorem trace_adjoint_mul_eq_vector_inner (X : Matrix I J ℂ) :
    Matrix.trace (Xᴴ*X) = star (vectorize X) ⬝ᵥ vectorize X := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, dotProduct, vectorize, Pi.star_apply,
    Fintype.sum_prod_type]
  exact sum_comm

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem realign_mulVec (A : Matrix (I × J) (I × J) ℂ) (X : Matrix I I ℂ) :
    realign A *ᵥ vectorize X = vectorize (choiAction A X) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    realign, vectorize, choiAction]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

omit [DecidableEq I] [DecidableEq J] in
/-- The matrix Gram really is the quadratic form of the physical channel,
on all complex input matrices. -/
theorem action_trace_eq_gram_form (A : Matrix (I × J) (I × J) ℂ)
    (hA : Aᴴ = A) (X : Matrix I I ℂ) :
    Matrix.trace ((choiAction A X)ᴴ * choiAction A X) =
      star (vectorize X) ⬝ᵥ (gramMatrix A *ᵥ vectorize X) := by
  rw [gramMatrix_eq_gram A hA, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    realign_mulVec, trace_adjoint_mul_eq_vector_inner]

/-- The trace-normalized Choi Gram is a contraction for the actual balanced
qutrit amplitude array used in the physical parent construction. -/
theorem balanced_gram_contraction (ψ : Fin 3 × J × K → ℂ)
    (hJ : traceInput (leftMarginal ψ) = (1/243 : ℂ) • 1)
    (hI : sharedMarginal ψ = (1/3 : ℂ) • 1) :
    (1 - (729 : ℂ) • gramMatrix (leftMarginal ψ)).PosSemidef := by
  let c : ℂ := (Real.sqrt 243 : ℝ)
  have hc : c*star c = 243 := by
    dsimp [c]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hV := stinespring_coisometry ψ c (1/243) hJ (by rw [hc]; norm_num)
  have hpos := (gramMatrix_posSemidef (leftMarginal ψ) (leftMarginal_hermitian ψ)).smul
    (by norm_num : (0 : ℂ) ≤ 729)
  have hh : (1 - (729 : ℂ) • gramMatrix (leftMarginal ψ)).IsHermitian :=
    Matrix.isHermitian_one.sub hpos.isHermitian
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro x
  let X : Matrix (Fin 3) (Fin 3) ℂ := fun a b => x (a,b)
  have hx : vectorize X = x := rfl
  have hbound := compression_trace_schwarz (stinespring ψ c) hV (inputLift (K := K) X)
  rw [← inputLift_adjoint, ← inputLift_mul, compression_input_trace ψ c (1/3) hI,
    compression_input_eq_action, hc] at hbound
  norm_num [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re] at hbound
  have hf := action_trace_eq_gram_form (leftMarginal ψ) (leftMarginal_hermitian ψ) X
  have hn := trace_adjoint_mul_eq_vector_inner X
  rw [hx] at hf hn
  apply Complex.nonneg_iff.mpr
  refine ⟨?_, (hh.im_star_dotProduct_mulVec_self x).symm⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, ← hf, ← hn]
  norm_num [Complex.sub_re, Complex.mul_re]
  nlinarith

end
end AME113Results.ChoiSchwarz
