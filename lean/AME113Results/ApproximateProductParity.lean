import AME113Results.TernaryClockConjugacy
import AME113Results.SixSiteCuts

/-! Genuine six-site product parity operators, with their exact local spectra. -/

namespace AME113Results.ApproximateProductParity

open OpenQuantumProblem35 SixSiteCuts ProductUnitaryAlgebra QutritRootSpectrum
open scoped Matrix

noncomputable section

/-- A physical six-site ternary product observable. Every included factor has
exactly the standard clock spectrum; factors outside the cut are identities. -/
structure Data (ζ : ℂ) (B : Cut) where
  localUnitary : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ
  outside : ∀ i, i ∉ B.val → localUnitary i = 1
  spectrum : ∀ i, i ∈ B.val → HasClockSpectrum ζ (localUnitary i)
  offset : Trit

def scalarUnitary {I : Type*} [Fintype I] [DecidableEq I]
    {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) : Matrix.unitaryGroup I ℂ :=
  ⟨ternaryCharacter ζ c • (1 : Matrix I I ℂ),Matrix.mem_unitaryGroup_iff'.mpr (by
    change (ternaryCharacter ζ c • (1 : Matrix I I ℂ))ᴴ*
      (ternaryCharacter ζ c • (1 : Matrix I I ℂ)) = 1
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,smul_smul,ternaryCharacter_star hζ,← ternaryCharacter_add hζ,
      neg_add_cancel,ternaryCharacter_zero,one_smul])⟩

def Data.unitary {ζ : ℂ} {B : Cut} (p : Data ζ B) (hζ : ζ^3 = 1) :
    Matrix.unitaryGroup (Config 11 3) ℂ :=
  scalarUnitary hζ p.offset*tensorUnitary p.localUnitary

theorem Data.unitary_coe {ζ : ℂ} {B : Cut} (p : Data ζ B) (hζ : ζ^3 = 1) :
    (p.unitary hζ : Matrix (Config 11 3) (Config 11 3) ℂ) =
      ternaryCharacter ζ p.offset • productMatrix (fun i => (p.localUnitary i : QutritMatrix)) := by
  change (ternaryCharacter ζ p.offset • (1 : Matrix (Config 11 3) (Config 11 3) ℂ))*
    productMatrix (fun i => (p.localUnitary i : QutritMatrix)) = _
  rw [Matrix.smul_mul,Matrix.one_mul]

end
end AME113Results.ApproximateProductParity
