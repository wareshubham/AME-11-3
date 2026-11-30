import AME113Results.RoundedProductWeyl
import AME113Results.TensorUnitaryPerturbation

/-! Physical product parities give an actual common-basis Weyl family. -/

namespace AME113Results.PhysicalRoundedWeylFamily

open OpenQuantumProblem35 SixSiteCuts ApproximateProductParity ProductUnitaryAlgebra
open ApproximateWeylIsotropy CommonParityFamily RoundedProductWeyl NCRoundingConstants
open TensorUnitaryPerturbation ParentWeylSupport QutritWeylCoordinates Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Six local errors of at most `114 ε`, together with the original `ε`
parity error, give exactly the `685 ε` global rounded error. -/
theorem roundedUnitary_small_error {ψ : StateVector 11 3} (hψ : ‖ψ‖ = 1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {B : Cut} (p : Data ζ B)
    (E : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) (w : PauliLabel 11) (c : Fin 11 → Trit)
    (hsupport : labelSupport w = B.val) (hout : ∀ i, i ∉ B.val → c i = 0)
    (hlocal : ∀ i, ‖(p.localUnitary i : QutritMatrix)-ternaryCharacter ζ (c i) •
      ((E i : QutritMatrix)*weyl ζ (w i)*(E i : QutritMatrix)ᴴ)‖ ≤ 114*epsilon)
    (hp : stateError (p.unitary hζ.pow_eq_one) ψ ≤ epsilon) :
    stateError (roundedUnitary hζ.pow_eq_one E w c p.offset) ψ ≤ xi := by
  have heq (i : Fin 11) (hi : i ∉ B.val) :
      p.localUnitary i = roundedLocal hζ.pow_eq_one E w c i := by
    have hw : w i = 0 := by
      by_contra hne
      exact hi (hsupport ▸ (mem_filter.mpr ⟨mem_univ i,hne⟩ : i ∈ labelSupport w))
    rw [p.outside i hi,roundedLocal_zero hζ.pow_eq_one E w c i hw (hout i hi)]
  have hdiff := tensorUnitary_state_difference_on p.localUnitary
    (roundedLocal hζ.pow_eq_one E w c) ψ hψ B.val heq
    (fun i _ => by rw [roundedLocal_coe]; exact hlocal i)
  rw [B.property] at hdiff
  have hphase : ‖matrixAct (roundedUnitary hζ.pow_eq_one E w c p.offset) ψ-
      matrixAct (p.unitary hζ.pow_eq_one) ψ‖ =
      ‖matrixAct (tensorUnitary (roundedLocal hζ.pow_eq_one E w c)) ψ-
        matrixAct (tensorUnitary p.localUnitary) ψ‖ := by
    rw [roundedUnitary_coe,p.unitary_coe,matrixAct_matrix_smul,matrixAct_matrix_smul,
      ← smul_sub,norm_smul,ternaryCharacter_norm hζ.pow_eq_one,one_mul]
    rfl
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (matrixAct (roundedUnitary hζ.pow_eq_one E w c p.offset) ψ)
    (matrixAct (p.unitary hζ.pow_eq_one) ψ) ψ
  rw [hphase,norm_sub_rev
    (matrixAct (tensorUnitary (roundedLocal hζ.pow_eq_one E w c)) ψ)
    (matrixAct (tensorUnitary p.localUnitary) ψ)] at ht
  change stateError (roundedUnitary hζ.pow_eq_one E w c p.offset) ψ ≤ _+
    stateError (p.unitary hζ.pow_eq_one) ψ at ht
  dsimp only [xi]
  norm_num only [Nat.cast_ofNat] at hdiff
  linarith

/-- The common product basis preserves AME, and every resulting actual
Weyl operator has the original six-cut support and the exact rounded error. -/
theorem exists_common_weyl_family {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (F : Finset Cut) (p : (B : F) → Data ζ B.val)
    (hp : ∀ B : F, stateError ((p B).unitary hζ.pow_eq_one) ψ ≤ epsilon) :
    ∃ φ : StateVector 11 3, IsAME φ ∧
      ∃ (w : F → PauliLabel 11) (c : F → Trit),
        (∀ B : F, labelSupport (w B) = B.val.val) ∧
        (∀ B : F, stateError (phasedUnitary hζ.pow_eq_one (c B) (w B)) φ ≤ xi) := by
  obtain ⟨E,w,c,hsupport,hout,hlocal⟩ := exists_common_local_labels hψ hζ F p epsilon
    epsilon_nonneg epsilon_small local_mu_small hp
  refine ⟨commonState E ψ,commonState_isAME hψ E,w,
    fun B => (p B).offset+∑ i, c B i,hsupport,fun B => ?_⟩
  have h := roundedUnitary_small_error hψ.1 hζ (p B) E (w B) (c B)
    (hsupport B) (hout B) (hlocal B) (hp B)
  rwa [roundedUnitary_error] at h

end
end AME113Results.PhysicalRoundedWeylFamily
