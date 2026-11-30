import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Exact matrix identities behind the shared-qutrit commutator

This module proves the algebraic identities with their actual matrix operations.
It is a supporting module for the physical parent-projector construction; its
lemmas do not introduce axioms or substitute assumptions for quantum rounding.
-/

namespace AME113Results.SharedQutritAlgebra

open scoped BigOperators Matrix

section ProjectionCommutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The commutator energy of two orthogonal projections is the difference of
their first and second alternating trace moments. -/
theorem projection_commutator_trace (P Q : Matrix ι ι ℂ)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hPP : P * P = P) (hQQ : Q * Q = Q) :
    Matrix.trace ((P*Q-Q*P)ᴴ * (P*Q-Q*P)) =
      2 * (Matrix.trace (P*Q) - Matrix.trace (P*Q*P*Q)) := by
  have hpoly : (Q*P-P*Q)*(P*Q-Q*P) =
      Q*(P*P)*Q - Q*P*Q*P - P*Q*P*Q + P*(Q*Q)*P := by
    noncomm_ring
  have hQP : Matrix.trace (Q*P*Q*P) = Matrix.trace (P*Q*P*Q) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Q (P*Q*P)
  have hQPQ : Matrix.trace (Q*P*Q) = Matrix.trace (P*Q) := by
    rw [Matrix.trace_mul_cycle, hQQ, Matrix.trace_mul_comm]
  have hPQP : Matrix.trace (P*Q*P) = Matrix.trace (P*Q) := by
    rw [Matrix.trace_mul_cycle, hPP]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hP, hQ, hpoly, hPP, hQQ, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    hQPQ, hPQP, hQP]
  ring

end ProjectionCommutator

abbrev QutritMatrix := Matrix (Fin 3) (Fin 3) ℂ

set_option maxHeartbeats 1200000 in
/-- The linearized Cayley--Hamilton identity for two traceless three-by-three
matrices.  Hermiticity is unnecessary for this polynomial identity. -/
theorem traceless_cayley_hamilton_linear (X Y : QutritMatrix)
    (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) :
    X*X*Y + X*Y*X + Y*X*X =
      (Matrix.trace (X*X) / 2) • Y + Matrix.trace (X*Y) • X +
        Matrix.trace (X*X*Y) • (1 : QutritMatrix) := by
  have hX₂ : X 2 2 = -(X 0 0 + X 1 1) := by
    simp only [Matrix.trace, Fin.sum_univ_three] at hX
    change X 0 0 + X 1 1 + X 2 2 = 0 at hX
    linear_combination hX
  have hY₂ : Y 2 2 = -(Y 0 0 + Y 1 1) := by
    simp only [Matrix.trace, Fin.sum_univ_three] at hY
    change Y 0 0 + Y 1 1 + Y 2 2 = 0 at hY
    linear_combination hY
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_three, hX₂, hY₂,
      Matrix.smul_apply] <;> ring

/-- Right-multiplying the polarized qutrit identity gives exactly the quartic
identity used in the complementary Choi Gram calculation. -/
theorem traceless_cayley_hamilton_quartic (X Y : QutritMatrix)
    (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) :
    X*X*Y*Y + X*Y*X*Y + Y*X*X*Y =
      (Matrix.trace (X*X) / 2) • (Y*Y) + Matrix.trace (X*Y) • (X*Y) +
        Matrix.trace (X*X*Y) • Y := by
  have h := congrArg (fun A : QutritMatrix => A*Y)
    (traceless_cayley_hamilton_linear X Y hX hY)
  simpa only [add_mul, Matrix.smul_mul, one_mul] using h

end AME113Results.SharedQutritAlgebra
