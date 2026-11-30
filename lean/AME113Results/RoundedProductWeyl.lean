import AME113Results.CommonParityFamily
import AME113Results.ApproximateWeylIsotropy
import AME113Results.NCRoundingConstants

/-! Exact product algebra for the common local Weyl rounding. -/

namespace AME113Results.RoundedProductWeyl

open OpenQuantumProblem35 SixSiteCuts ApproximateProductParity ProductUnitaryAlgebra
open QutritWeylCoordinates QutritWeylAlgebra ApproximateWeylIsotropy
open DiagonalTernaryParity ParentWeylSupport Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def roundedLocal {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit)
    (i : Fin n) : Matrix.unitaryGroup (Fin 3) ℂ :=
  scalarUnitary hζ (c i)*(E i*weylUnitary hζ (w i)*star (E i))

theorem roundedLocal_coe {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit)
    (i : Fin n) :
    (roundedLocal hζ E w c i : QutritMatrix) = ternaryCharacter ζ (c i) •
      ((E i : QutritMatrix)*weyl ζ (w i)*(E i : QutritMatrix)ᴴ) := by
  change (ternaryCharacter ζ (c i) • (1 : QutritMatrix))*_ = _
  rw [Matrix.smul_mul,Matrix.one_mul]
  rfl

theorem roundedLocal_zero {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit)
    (i : Fin n) (hw : w i = 0) (hc : c i = 0) : roundedLocal hζ E w c i = 1 := by
  apply Subtype.ext
  rw [roundedLocal_coe,hw,hc,ternaryCharacter_zero,local_zero,Matrix.mul_one,one_smul]
  exact Unitary.coe_mul_star_self (E i)

theorem productMatrix_scalar (a : Fin n → ℂ) (A : Fin n → QutritMatrix) :
    productMatrix (fun i => a i • A i) = (∏ i, a i) • productMatrix A := by
  ext x y
  simp only [productMatrix,Matrix.smul_apply,smul_eq_mul]
  exact prod_mul_distrib

theorem rounded_tensor {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit) :
    (tensorUnitary (roundedLocal hζ E w c) : Matrix (Config n 3) (Config n 3) ℂ) =
      ternaryCharacter ζ (∑ i, c i) •
        ((tensorUnitary E : Matrix (Config n 3) (Config n 3) ℂ)*weylMatrix ζ w*
          (tensorUnitary E : Matrix (Config n 3) (Config n 3) ℂ)ᴴ) := by
  change productMatrix (fun i => (roundedLocal hζ E w c i : QutritMatrix)) = _
  simp only [roundedLocal_coe]
  rw [productMatrix_scalar,← character_sum hζ]
  congr 1
  rw [← productMatrix_mul,← productMatrix_mul,← productMatrix_adjoint]
  rfl

def roundedUnitary {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit)
    (offset : Trit) : Matrix.unitaryGroup (Config n 3) ℂ :=
  scalarUnitary hζ offset*tensorUnitary (roundedLocal hζ E w c)

theorem roundedUnitary_coe {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit)
    (offset : Trit) :
    (roundedUnitary hζ E w c offset : Matrix (Config n 3) (Config n 3) ℂ) =
      ternaryCharacter ζ offset • (tensorUnitary (roundedLocal hζ E w c) :
        Matrix (Config n 3) (Config n 3) ℂ) := by
  change (ternaryCharacter ζ offset • (1 : Matrix (Config n 3) (Config n 3) ℂ))*_ = _
  rw [Matrix.smul_mul,Matrix.one_mul]

theorem roundedUnitary_conjugate {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit)
    (offset : Trit) :
    roundedUnitary hζ E w c offset =
      tensorUnitary E*phasedUnitary hζ (offset+∑ i, c i) w*star (tensorUnitary E) := by
  apply Subtype.ext
  change (roundedUnitary hζ E w c offset : Matrix (Config n 3) (Config n 3) ℂ) =
    (tensorUnitary E : Matrix (Config n 3) (Config n 3) ℂ)*
      (phasedUnitary hζ (offset+∑ i, c i) w : Matrix (Config n 3) (Config n 3) ℂ)*
        (tensorUnitary E : Matrix (Config n 3) (Config n 3) ℂ)ᴴ
  rw [roundedUnitary_coe,rounded_tensor,phasedUnitary_coe]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,ternaryCharacter_add hζ]

def commonState (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (ψ : StateVector n 3) :
    StateVector n 3 := matrixAct (star (tensorUnitary E) : Matrix.unitaryGroup (Config n 3) ℂ) ψ

theorem commonState_isAME {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (E : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) : IsAME (commonState E ψ) := by
  unfold commonState
  rw [tensorUnitary_star]
  exact isAME_productBasisTransform hψ (fun i => (star (E i) : QutritMatrix))
    (fun i => ⟨Unitary.coe_mul_star_self (star (E i)),Unitary.coe_star_mul_self (star (E i))⟩)

theorem roundedUnitary_error {ζ : ℂ} (hζ : ζ^3 = 1)
    (E : Fin n → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel n) (c : Fin n → Trit)
    (offset : Trit) (ψ : StateVector n 3) :
    stateError (roundedUnitary hζ E w c offset) ψ =
      stateError (phasedUnitary hζ (offset+∑ i, c i) w) (commonState E ψ) := by
  rw [roundedUnitary_conjugate]
  simpa only [star_star,commonState] using stateError_conjugate (star (tensorUnitary E))
    (phasedUnitary hζ (offset+∑ i, c i) w) ψ

end
end AME113Results.RoundedProductWeyl
