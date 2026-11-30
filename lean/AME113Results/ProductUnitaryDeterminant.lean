import AME113Results.ProductUnitaryAlgebra

/-! The determinant of the actual bundled unitary commutator is one. -/

namespace AME113Results.ProductUnitaryAlgebra

open scoped Matrix

theorem det_unitaryCommutator {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Matrix.unitaryGroup I ℂ) :
    Matrix.det ((unitaryCommutator U V : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = 1 := by
  have hU : Matrix.det (U : Matrix I I ℂ) *
      Matrix.det ((star U : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = 1 := by
    have h := congrArg (Matrix.det (R := ℂ)) (Unitary.coe_mul_star_self U)
    simpa only [Matrix.det_mul, Matrix.det_one] using h
  have hV : Matrix.det (V : Matrix I I ℂ) *
      Matrix.det ((star V : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = 1 := by
    have h := congrArg (Matrix.det (R := ℂ)) (Unitary.coe_mul_star_self V)
    simpa only [Matrix.det_mul, Matrix.det_one] using h
  change Matrix.det (((U : Matrix I I ℂ)*(V : Matrix I I ℂ))*
    ((star U : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ)*
    ((star V : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ)) = 1
  simp only [Matrix.det_mul]
  calc
    _ = (Matrix.det (U : Matrix I I ℂ) *
        Matrix.det ((star U : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ)) *
      (Matrix.det (V : Matrix I I ℂ) *
        Matrix.det ((star V : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ)) := by ring
    _ = 1 := by rw [hU,hV,one_mul]

end AME113Results.ProductUnitaryAlgebra
