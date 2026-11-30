import AME113Results.ComplementaryChoiGram
import AME113Results.QutritTopRay
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# Actual Hermitian coordinates for a qutrit Gram

The nine Hermitian matrix units below form a complex orthonormal basis of all
three-by-three matrices. A Gram preserving adjoints therefore becomes a real
symmetric matrix in this basis. This realizes its real Hermitian eigenspace
without assuming an eigenbasis with additional properties.
-/

namespace AME113Results.QutritHermitianCoordinates

open Finset ComplementaryChoiGram
open scoped BigOperators Matrix ComplexOrder

noncomputable section

abbrev Idx := Fin 3 × Fin 3
abbrev QMat := Matrix (Fin 3) (Fin 3) ℂ
abbrev SuperMat := Matrix Idx Idx ℂ

def halfRoot : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem star_halfRoot : star halfRoot = halfRoot := by
  simp [halfRoot]

theorem halfRoot_mul : halfRoot * halfRoot = 1/2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← pow_two, halfRoot, inv_pow]
  rw [hs]
  norm_num

/-- The diagonal units and normalized real and imaginary off-diagonal units. -/
def basisMatrix (p : Idx) : QMat :=
  if p.1 = p.2 then Matrix.single p.1 p.1 1
  else if p.1 < p.2 then halfRoot • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)
  else (Complex.I * halfRoot) • (Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1)

def basisChange : SuperMat := fun x p => basisMatrix p x.1 x.2

set_option maxHeartbeats 800000 in
theorem basisMatrix_hermitian (p : Idx) : (basisMatrix p).IsHermitian := by
  rcases p with ⟨a,b⟩
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [basisMatrix, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, star_halfRoot,
      star_mul, Complex.star_def, Fin.lt_def, Fin.ext_iff] <;> ring

set_option maxHeartbeats 1200000 in
theorem basisChange_star_mul : basisChangeᴴ * basisChange = 1 := by
  ext x y
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
      basisChange, basisMatrix, Matrix.single_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      star_halfRoot, star_mul, Complex.star_def, mul_assoc, halfRoot_mul,
      Fin.lt_def, Fin.ext_iff] <;>
    ring_nf
  all_goals norm_num [pow_two, halfRoot_mul, show (starRingEnd ℂ) halfRoot = halfRoot from star_halfRoot]

/-- The change of basis is an actual unitary nine-by-nine matrix. -/
def basisUnitary : Matrix.unitaryGroup Idx ℂ :=
  ⟨basisChange, Matrix.mem_unitaryGroup_iff'.mpr basisChange_star_mul⟩

theorem basisChange_mul_star : basisChange * basisChangeᴴ = 1 := by
  exact Matrix.mem_unitaryGroup_iff.mp basisUnitary.property

/-- The adjoint involution on vectorized qutrit matrices. -/
def adjointVector (x : Idx → ℂ) : Idx → ℂ := fun p => star (x (p.2,p.1))

def coordinateMatrix (x : Idx → ℂ) : QMat := fun a b => x (a,b)

theorem real_coordinates_hermitian (v : Idx → ℝ) :
    (coordinateMatrix (basisChange *ᵥ (fun p => (v p : ℂ)))).IsHermitian := by
  have he : coordinateMatrix (basisChange *ᵥ (fun p => (v p : ℂ))) =
      ∑ p, (v p : ℂ) • basisMatrix p := by
    ext i j
    simp [coordinateMatrix, Matrix.mulVec, dotProduct, basisChange, Matrix.sum_apply,
      Matrix.smul_apply, mul_comm]
  rw [he]
  change (∑ p, (v p : ℂ) • basisMatrix p)ᴴ = _
  rw [Matrix.conjTranspose_sum]
  apply sum_congr rfl
  intro p _
  exact (basisMatrix_hermitian p).smul (show IsSelfAdjoint (v p : ℂ) from Complex.conj_ofReal _)

theorem matrix_trace_pair_real (X Y : QMat) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    star (Matrix.trace (X*Y)) = Matrix.trace (X*Y) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq]
  exact Matrix.trace_mul_comm _ _

/-- Vectorization uses the same matrix-unit ordering as the Choi Gram. -/
def matrixVector (X : QMat) : Idx → ℂ := fun p => X p.1 p.2

@[simp] theorem coordinateMatrix_matrixVector (X : QMat) :
    coordinateMatrix (matrixVector X) = X := rfl

@[simp] theorem matrixVector_coordinateMatrix (x : Idx → ℂ) :
    matrixVector (coordinateMatrix x) = x := rfl

def PreservesHermitian (M : SuperMat) : Prop :=
  ∀ X : QMat, X.IsHermitian → (coordinateMatrix (M *ᵥ matrixVector X)).IsHermitian

/-- A transformed matrix entry is the trace pairing of two Hermitian matrices. -/
theorem transformed_entry (M : SuperMat) (p q : Idx) :
    (basisChangeᴴ * M * basisChange) p q =
      Matrix.trace (basisMatrix p * coordinateMatrix (M *ᵥ matrixVector (basisMatrix q))) := by
  have hs (a b : Fin 3) : star (basisMatrix p a b) = basisMatrix p b a :=
    congrFun (congrFun (basisMatrix_hermitian p).eq b) a
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisChange, Matrix.trace,
    Matrix.diag, coordinateMatrix, matrixVector, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, hs]
  rw [sum_comm]

/-- The actual real matrix of a Hermitian-preserving operator. -/
def realRepresentative (M : SuperMat) : Matrix Idx Idx ℝ :=
  (basisChangeᴴ * M * basisChange).map Complex.re

theorem realRepresentative_cast (M : SuperMat) (hM : PreservesHermitian M) :
    (realRepresentative M).map Complex.ofReal = basisChangeᴴ * M * basisChange := by
  ext p q
  change (((basisChangeᴴ * M * basisChange) p q).re : ℂ) = _
  apply Complex.conj_eq_iff_re.mp
  rw [transformed_entry]
  exact matrix_trace_pair_real _ _ (basisMatrix_hermitian p)
    (hM _ (basisMatrix_hermitian q))

theorem realRepresentative_symmetric (M : SuperMat) (hM : M.IsHermitian)
    (hpres : PreservesHermitian M) : (realRepresentative M).IsHermitian := by
  have hh : (basisChangeᴴ * M * basisChange).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_mul basisChange hM
  have hc := realRepresentative_cast M hpres
  ext p q
  have h := congrFun (congrFun hh.eq p) q
  rw [← hc] at h
  have hr := congrArg Complex.re h
  simpa [Matrix.conjTranspose_apply] using hr

/-- Positivity passes to the real Hermitian-coordinate matrix. -/
theorem realRepresentative_posSemidef (M : SuperMat) (hM : M.PosSemidef)
    (hpres : PreservesHermitian M) : (realRepresentative M).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (realRepresentative_symmetric M hM.isHermitian hpres)
  intro x
  have h := (hM.conjTranspose_mul_mul_same basisChange).dotProduct_mulVec_nonneg
    (fun p => (x p : ℂ))
  rw [← realRepresentative_cast M hpres] at h
  have hr := (Complex.nonneg_iff.mp h).1
  simpa [Matrix.mulVec, dotProduct, Complex.mul_re, Complex.mul_im] using hr

/-- Operator trace is unchanged by the concrete unitary coordinate map. -/
theorem realRepresentative_trace (M : SuperMat) :
    Matrix.trace (realRepresentative M) = (Matrix.trace M).re := by
  have ht : Matrix.trace (basisChangeᴴ * M * basisChange) = Matrix.trace M := by
    rw [Matrix.trace_mul_cycle, basisChange_mul_star, one_mul]
  rw [← ht]
  simp [realRepresentative, Matrix.trace]

/-- The real matrix has exactly the same second trace moment. -/
theorem realRepresentative_square_trace (M : SuperMat) (hpres : PreservesHermitian M) :
    Matrix.trace (realRepresentative M * realRepresentative M) = (Matrix.trace (M*M)).re := by
  have hm : (realRepresentative M * realRepresentative M).map Complex.ofReal =
      (basisChangeᴴ * M * basisChange) * (basisChangeᴴ * M * basisChange) := by
    simp only [← realRepresentative_cast M hpres]
    ext p q
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hp : (basisChangeᴴ * M * basisChange) * (basisChangeᴴ * M * basisChange) =
      basisChangeᴴ * (M*M) * basisChange := by
    calc
      _ = basisChangeᴴ * M * (basisChange*basisChangeᴴ) * M * basisChange := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [basisChange_mul_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hp] at hm
  have ht := congrArg (fun A : SuperMat => (Matrix.trace A).re) hm
  have hc : Matrix.trace (basisChangeᴴ * (M*M) * basisChange) = Matrix.trace (M*M) := by
    rw [Matrix.trace_mul_cycle, basisChange_mul_star, one_mul]
  rw [hc] at ht
  simpa [Matrix.trace] using ht

theorem preservesHermitian_one : PreservesHermitian (1 : SuperMat) := by
  intro X hX
  simpa only [Matrix.one_mulVec, coordinateMatrix_matrixVector] using hX

theorem preservesHermitian_sub (M N : SuperMat)
    (hM : PreservesHermitian M) (hN : PreservesHermitian N) : PreservesHermitian (M-N) := by
  intro X hX
  have he : coordinateMatrix ((M-N) *ᵥ matrixVector X) =
      coordinateMatrix (M *ᵥ matrixVector X)-coordinateMatrix (N *ᵥ matrixVector X) := by
    ext a b
    simp [coordinateMatrix, Matrix.sub_mulVec]
  rw [he]
  exact (hM X hX).sub (hN X hX)

theorem realRepresentative_sub (M N : SuperMat) :
    realRepresentative (M-N) = realRepresentative M-realRepresentative N := by
  ext p q
  simp [realRepresentative, Matrix.mul_sub, Matrix.sub_mul]

theorem realRepresentative_one : realRepresentative (1 : SuperMat) = 1 := by
  simp only [realRepresentative, Matrix.mul_one, basisChange_star_mul]
  ext p q
  by_cases hp : p = q <;> simp [Matrix.one_apply, hp]

theorem realRepresentative_contraction (M : SuperMat) (hM : (1-M).PosSemidef)
    (hpres : PreservesHermitian M) : (1-realRepresentative M).PosSemidef := by
  have h := realRepresentative_posSemidef (1-M) hM
    (preservesHermitian_sub 1 M preservesHermitian_one hpres)
  simpa only [realRepresentative_sub, realRepresentative_one] using h

variable {J : Type*} [Fintype J]

/-- Choi Grams commute with the matrix-adjoint real structure. -/
theorem gram_adjoint_coeff (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ)
    (hA : A.IsHermitian) (a b c d : Fin 3) :
    star (gram A a b c d) = gram A b a d c := by
  have hb (i j : Fin 3) : (block A i j)ᴴ = block A j i := by
    ext k l
    exact congrFun (congrFun hA.eq (j,k)) (i,l)
  simp only [gram, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hb]
  exact Matrix.trace_mul_comm _ _

/-- The Gram sends a Hermitian matrix to a Hermitian matrix. -/
theorem gram_preserves_adjoint (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ)
    (hA : A.IsHermitian) (x : Idx → ℂ) :
    adjointVector (gramMatrix A *ᵥ x) = gramMatrix A *ᵥ adjointVector x := by
  ext p
  simp only [adjointVector, Matrix.mulVec, dotProduct, gramMatrix,
    star_sum, star_mul, gram_adjoint_coeff A hA, Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  exact mul_comm _ _


/-- This is an unconditional property of any Hermitian Choi matrix. -/
theorem gram_preservesHermitian (A : Matrix (Fin 3 × J) (Fin 3 × J) ℂ)
    (hA : A.IsHermitian) : PreservesHermitian (gramMatrix A) := by
  intro X hX
  have hx : adjointVector (matrixVector X) = matrixVector X := by
    funext p
    exact congrFun (congrFun hX.eq p.1) p.2
  have he := gram_preserves_adjoint A hA (matrixVector X)
  rw [hx] at he
  ext a b
  exact congrFun he (a,b)

end
end AME113Results.QutritHermitianCoordinates
