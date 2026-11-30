import AME113Results.ApproximateProductParity

/-! Conjugating actual diagonal product parities into the original physical bases. -/

namespace AME113Results.ProductParityConjugation

open OpenQuantumProblem35 SixSiteCuts ApproximateProductParity ProductUnitaryAlgebra
open TernaryClockConjugacy DiagonalTernaryParity QutritRootSpectrum
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

def diagonalUnitary {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) (a : Fin n → Trit) :
    Matrix.unitaryGroup (Config n 3) ℂ :=
  scalarUnitary hζ c*tensorUnitary (fun i => bundledSlopeClock hζ (a i))

theorem diagonalUnitary_coe {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) (a : Fin n → Trit) :
    (diagonalUnitary hζ c a : Matrix (Config n 3) (Config n 3) ℂ) = phaseMatrix ζ c a := by
  change (ternaryCharacter ζ c • (1 : Matrix (Config n 3) (Config n 3) ℂ))*
    productMatrix (fun i => slopeClock ζ (a i)) = _
  rw [Matrix.smul_mul,Matrix.one_mul]
  rfl

def conjugatedData {ζ : ℂ} (hζ : ζ^3 = 1) (B : Cut) (c : Trit) (a : Fin 11 → Trit)
    (ha : ∀ i, i ∈ B.val → a i ≠ 0) (hout : ∀ i, i ∉ B.val → a i = 0)
    (C : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) : Data ζ B where
  localUnitary i := star (C i)*bundledSlopeClock hζ (a i)*C i
  outside i hi := by
    apply Subtype.ext
    change (C i : QutritMatrix)ᴴ*slopeClock ζ (a i)*(C i : QutritMatrix) = 1
    rw [hout i hi,slopeClock_zero,Matrix.mul_one]
    exact Unitary.coe_star_mul_self (C i)
  spectrum i hi := by
    have h := spectrum_unitary_conjugate (slopeClock_spectrum ζ (a i) (ha i hi)) (star (C i))
    change HasClockSpectrum ζ ((C i : QutritMatrix)ᴴ*slopeClock ζ (a i)*
      ((C i : QutritMatrix)ᴴ)ᴴ) at h
    rw [Matrix.conjTranspose_conjTranspose] at h
    exact h
  offset := c

theorem conjugatedData_unitary {ζ : ℂ} (hζ : ζ^3 = 1) (B : Cut) (c : Trit)
    (a : Fin 11 → Trit) (ha : ∀ i, i ∈ B.val → a i ≠ 0)
    (hout : ∀ i, i ∉ B.val → a i = 0) (C : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) :
    (conjugatedData hζ B c a ha hout C).unitary hζ =
      star (tensorUnitary C)*diagonalUnitary hζ c a*tensorUnitary C := by
  have ht : tensorUnitary (conjugatedData hζ B c a ha hout C).localUnitary =
      star (tensorUnitary C)*tensorUnitary (fun i => bundledSlopeClock hζ (a i))*tensorUnitary C := by
    rw [tensorUnitary_star,tensorUnitary_mul,tensorUnitary_mul]
    rfl
  rw [Data.unitary,ht]
  apply Subtype.ext
  change (ternaryCharacter ζ c • (1 : Matrix (Config 11 3) (Config 11 3) ℂ))*
      (((tensorUnitary C : Matrix (Config 11 3) (Config 11 3) ℂ)ᴴ*
        (tensorUnitary (fun i => bundledSlopeClock hζ (a i)) : Matrix (Config 11 3) (Config 11 3) ℂ))*
          (tensorUnitary C : Matrix (Config 11 3) (Config 11 3) ℂ)) =
      ((tensorUnitary C : Matrix (Config 11 3) (Config 11 3) ℂ)ᴴ*
        ((ternaryCharacter ζ c • (1 : Matrix (Config 11 3) (Config 11 3) ℂ))*
          (tensorUnitary (fun i => bundledSlopeClock hζ (a i)) : Matrix (Config 11 3) (Config 11 3) ℂ)))*
            (tensorUnitary C : Matrix (Config 11 3) (Config 11 3) ℂ)
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_assoc]

theorem conjugatedData_error {ζ : ℂ} (hζ : ζ^3 = 1) (B : Cut) (c : Trit)
    (a : Fin 11 → Trit) (ha : ∀ i, i ∈ B.val → a i ≠ 0)
    (hout : ∀ i, i ∉ B.val → a i = 0) (C : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ)
    (ψ : StateVector 11 3) :
    stateError ((conjugatedData hζ B c a ha hout C).unitary hζ) ψ =
      ‖matrixAct (phaseMatrix ζ c a) (matrixAct (tensorUnitary C) ψ)-
        matrixAct (tensorUnitary C) ψ‖ := by
  rw [conjugatedData_unitary,stateError_conjugate]
  unfold stateError
  rw [diagonalUnitary_coe]

end
end AME113Results.ProductParityConjugation
