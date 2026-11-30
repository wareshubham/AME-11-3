import AME113Results.QutritScalarRounding
import AME113Results.QutritDiagonalRounding

/-! Basis covariance and perturbation estimates for projective commutators. -/
namespace AME113Results.QutritConjugation

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands QutritMonomial QutritWeylAlgebra
  QutritWeylProjection QutritShiftGauge QutritScalarRounding Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

abbrev conjugation (U : Matrix.unitaryGroup (Fin 3) ℂ) : QutritMatrix ≃⋆ₐ[ℂ] QutritMatrix :=
  Unitary.conjStarAlgAut ℂ QutritMatrix U

theorem conjugation_apply (U : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    conjugation U A = (U : QutritMatrix)*A*(U : QutritMatrix)ᴴ := rfl

theorem conjugation_norm (U : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    ‖conjugation U A‖ = ‖A‖ := norm_unitary_conjugate U A

theorem conjugation_cancel (U : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    conjugation U (conjugation (star U) A) = A := by
  simpa only [Unitary.conjStarAlgAut_symm] using (conjugation U).apply_symm_apply A

theorem conjugation_star_cancel (U : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    conjugation (star U) (conjugation U A) = A := by
  simpa only [star_star] using conjugation_cancel (star U) A

theorem conjugation_comp (U V : Matrix.unitaryGroup (Fin 3) ℂ) (A : QutritMatrix) :
    conjugation (U*V) A = conjugation U (conjugation V A) :=
  Unitary.conjStarAlgAut_mul_apply U V A

theorem spectrum_conjugation {ζ : ℂ} {A : QutritMatrix} (hA : HasClockSpectrum ζ A)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) : HasClockSpectrum ζ (conjugation U A) := by
  obtain ⟨V,hV⟩ := hA
  refine ⟨U*V,?_⟩
  change conjugation U A = conjugation (U*V) (clock ζ)
  rw [conjugation_comp]
  exact congrArg (conjugation U) hV

def projective (ζ : ℂ) (q : Trit) (A B : QutritMatrix) : QutritMatrix :=
  A*B-(ternaryCharacter ζ q) • (B*A)

theorem projective_conjugation (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (ζ : ℂ) (q : Trit) (A B : QutritMatrix) :
    projective ζ q (conjugation U A) (conjugation U B) =
      conjugation U (projective ζ q A B) := by
  simp only [projective,map_sub,map_mul,map_smul]

theorem projective_smul_left (ζ c : ℂ) (q : Trit) (A B : QutritMatrix) :
    projective ζ q (c • A) B = c • projective ζ q A B := by
  simp only [projective,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul]
  rw [mul_comm (ternaryCharacter ζ q) c]

theorem projective_perturb {ζ : ℂ} (hζ : ζ^3 = 1)
    (q : Trit) (B T : QutritMatrix) (W : Matrix.unitaryGroup (Fin 3) ℂ) :
    ‖projective ζ q T (W : QutritMatrix)‖ ≤
      ‖projective ζ q B (W : QutritMatrix)‖+2*‖T-B‖ := by
  have he : projective ζ q T (W : QutritMatrix) =
      projective ζ q B (W : QutritMatrix)+
        ((T-B)*(W : QutritMatrix)-(ternaryCharacter ζ q) • ((W : QutritMatrix)*(T-B))) := by
    simp only [projective,Matrix.sub_mul,Matrix.mul_sub,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have ht := norm_sub_le ((T-B)*(W : QutritMatrix))
    ((ternaryCharacter ζ q) • ((W : QutritMatrix)*(T-B)))
  rw [CStarRing.norm_mul_coe_unitary,norm_smul,ternaryCharacter_norm hζ,
    CStarRing.norm_coe_unitary_mul,one_mul] at ht
  linarith

theorem weyl_clock (ζ : ℂ) : weyl ζ (0,1) = clock ζ := by
  rw [weyl_zero_shift]
  simp only [one_mul,ternaryCharacter_finTrit,clock]

theorem clock_fixed_of_commute (ζ : ℂ) (D : Matrix.unitaryGroup (Fin 3) ℂ)
    (hD : (D : QutritMatrix)*clock ζ = clock ζ*(D : QutritMatrix)) :
    conjugation (star D) (clock ζ) = clock ζ := by
  have hunit : (D : QutritMatrix)ᴴ*(D : QutritMatrix) = 1 := Unitary.coe_star_mul_self D
  rw [conjugation,Unitary.conjStarAlgAut_star_apply]
  change (D : QutritMatrix)ᴴ*clock ζ*(D : QutritMatrix) = clock ζ
  rw [Matrix.mul_assoc,← hD,← Matrix.mul_assoc,hunit,one_mul]

theorem transport_rounding (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (A M : QutritMatrix) (c : ℂ) {ε : ℝ}
    (h : ‖conjugation (star U) A-c • M‖ ≤ ε) :
    ‖A-c • conjugation U M‖ ≤ ε := by
  have hn := conjugation_norm U (conjugation (star U) A-c • M)
  rw [map_sub,map_smul,conjugation_cancel] at hn
  exact hn ▸ h

end
end AME113Results.QutritConjugation
