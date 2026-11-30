import AME113Results.DiagonalTernaryParity
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-! Nonzero ternary slopes are exact changes of basis of the standard qutrit clock. -/

namespace AME113Results.TernaryClockConjugacy

open DiagonalTernaryParity QutritRootSpectrum
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

def permutationUnitary {I : Type*} [Fintype I] [DecidableEq I]
    (e : Equiv.Perm I) : Matrix.unitaryGroup I ℂ :=
  ⟨e.permMatrix ℂ,Matrix.mem_unitaryGroup_iff'.mpr (by
    change (e.permMatrix ℂ)ᴴ*e.permMatrix ℂ = 1
    rw [Matrix.conjTranspose_permMatrix,← Matrix.permMatrix_mul]
    simp)⟩

theorem permutation_conjugate_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (e : Equiv.Perm I) (d : I → ℂ) :
    (permutationUnitary e : Matrix I I ℂ)*Matrix.diagonal d*
      (permutationUnitary e : Matrix I I ℂ)ᴴ = Matrix.diagonal (d ∘ e) := by
  change e.permMatrix ℂ*Matrix.diagonal d*(e.permMatrix ℂ)ᴴ = _
  rw [Matrix.conjTranspose_permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.submatrix_apply,Matrix.diagonal_apply,Equiv.Perm.inv_def]

theorem slopeClock_spectrum (ζ : ℂ) (a : Trit) (ha : a ≠ 0) :
    HasClockSpectrum ζ (slopeClock ζ a) := by
  let e : Equiv.Perm (Fin 3) := Equiv.mulLeft₀ (G₀ := Trit) a ha
  refine ⟨permutationUnitary e,?_⟩
  rw [clock,permutation_conjugate_diagonal]
  rfl

@[simp] theorem slopeClock_zero (ζ : ℂ) : slopeClock ζ 0 = 1 := by
  have hz (j : Fin 3) : coordinateProduct 0 j = 0 := @zero_mul Trit inferInstance j
  ext i j
  simp [slopeClock,hz,Matrix.diagonal_apply,Matrix.one_apply]

theorem slopeClock_unitary {ζ : ℂ} (hζ : ζ^3 = 1) (a : Trit) :
    slopeClock ζ a ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  by_cases ha : a = 0
  · simp [ha]
  · exact hasClockSpectrum_unitary hζ (slopeClock_spectrum ζ a ha)

def bundledSlopeClock {ζ : ℂ} (hζ : ζ^3 = 1) (a : Trit) :
    Matrix.unitaryGroup (Fin 3) ℂ := ⟨slopeClock ζ a,slopeClock_unitary hζ a⟩

theorem spectrum_unitary_conjugate {ζ : ℂ} {A : QutritMatrix}
    (hA : HasClockSpectrum ζ A) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    HasClockSpectrum ζ ((U : QutritMatrix)*A*(U : QutritMatrix)ᴴ) := by
  obtain ⟨V,rfl⟩ := hA
  refine ⟨U*V,?_⟩
  change (U : QutritMatrix)*((V : QutritMatrix)*clock ζ*(V : QutritMatrix)ᴴ)*
    (U : QutritMatrix)ᴴ =
      ((U : QutritMatrix)*(V : QutritMatrix))*clock ζ*
        ((U : QutritMatrix)*(V : QutritMatrix))ᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end
end AME113Results.TernaryClockConjugacy
