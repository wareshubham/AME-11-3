import AME113Results.ParentProjectiveCommutation
import AME113Results.QutritCommonWeylRounding
import AME113Results.ParentWeylSupport

/-! One common local Weyl basis for the actual family of physical six-cut parities. -/

namespace AME113Results.CommonParityFamily

open OpenQuantumProblem35 SixSiteCuts ApproximateProductParity ProductUnitaryAlgebra
open ParentProjectiveCommutation QutritCommonWeylRounding QutritRootSpectrum
open QutritWeylCoordinates QutritWeylAlgebra ParentWeylSupport Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false

abbrev SiteIndex (F : Finset Cut) (i : Fin 11) := {B : F // i ∈ B.val.val}

/-- All rounded labels have exactly their original six-site support. The
basis at each site is common to the entire physical cut family. -/
theorem exists_common_local_labels {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (F : Finset Cut) (p : (B : F) → Data ζ B.val)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : 48*ε^2 < 1/4) (hμ : 6*ε < 1/290)
    (hp : ∀ B : F, stateError ((p B).unitary hζ.pow_eq_one) ψ ≤ ε) :
    ∃ (E : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ)
      (w : F → PauliLabel 11) (c : F → Fin 11 → Trit),
      (∀ B : F, labelSupport (w B) = B.val.val) ∧
      (∀ (B : F) i, i ∉ B.val.val → c B i = 0) ∧
      (∀ (B : F) i,
        ‖((p B).localUnitary i : QutritMatrix)-ternaryCharacter ζ (c B i) •
          ((E i : QutritMatrix)*weyl ζ (w B i)*(E i : QutritMatrix)ᴴ)‖ ≤ 114*ε) := by
  classical
  have hsite (i : Fin 11) :
      ∃ (E : Matrix.unitaryGroup (Fin 3) ℂ) (w : SiteIndex F i → Trit × Trit)
        (c : SiteIndex F i → Trit), ∀ B : SiteIndex F i,
          w B ≠ 0 ∧
          ‖((p B.val).localUnitary i : QutritMatrix)-ternaryCharacter ζ (c B) •
            ((E : QutritMatrix)*weyl ζ (w B)*(E : QutritMatrix)ᴴ)‖ ≤ 114*ε := by
    by_cases hnonempty : Nonempty (SiteIndex F i)
    · let : Nonempty (SiteIndex F i) := hnonempty
      have hc (B C : SiteIndex F i) : ∃ t : Trit,
          ‖((p B.val).localUnitary i : QutritMatrix)*((p C.val).localUnitary i : QutritMatrix)-
            ternaryCharacter ζ t • (((p C.val).localUnitary i : QutritMatrix)*
              ((p B.val).localUnitary i : QutritMatrix))‖ ≤ 6*ε := by
        by_cases hBC : B.val = C.val
        · rw [hBC]
          refine ⟨0,?_⟩
          simp only [ternaryCharacter_zero,one_smul,sub_self,norm_zero]
          positivity
        · have hcuts : B.val.val ≠ C.val.val := fun he => hBC (Subtype.ext he)
          exact parity_projective_commutation hψ hζ hcuts (p B.val) (p C.val) i
            B.property C.property ε hε hsmall (hp B.val) (hp C.val)
      obtain ⟨E,w,c,h⟩ := exists_common_weyl_rounding hζ
        (fun B : SiteIndex F i => ((p B.val).localUnitary i : QutritMatrix))
        (fun B => (p B.val).spectrum i B.property) (show 0 ≤ 6*ε by positivity) hμ hc
      refine ⟨E,w,c,fun B => ⟨(h B).1,?_⟩⟩
      convert (h B).2 using 1
      ring
    · refine ⟨1,fun _ => 0,fun _ => 0,fun B => ?_⟩
      exact (hnonempty ⟨B⟩).elim
  choose E ws cs hs using hsite
  let w : F → PauliLabel 11 := fun B i => if hi : i ∈ B.val.val then ws i ⟨B,hi⟩ else 0
  let c : F → Fin 11 → Trit := fun B i => if hi : i ∈ B.val.val then cs i ⟨B,hi⟩ else 0
  refine ⟨E,w,c,?_,?_,?_⟩
  · intro B
    ext i
    simp only [labelSupport,mem_filter,mem_univ,true_and]
    by_cases hi : i ∈ B.val.val
    · simp only [w,dif_pos hi]
      exact iff_of_true (hs i ⟨B,hi⟩).1 hi
    · simp [w,hi]
  · intro B i hi
    simp [c,hi]
  · intro B i
    by_cases hi : i ∈ B.val.val
    · simpa only [w,c,dif_pos hi] using (hs i ⟨B,hi⟩).2
    · have he : (E i : QutritMatrix)*(E i : QutritMatrix)ᴴ = 1 := Unitary.coe_mul_star_self (E i)
      rw [(p B).outside i hi]
      simp only [w,c,dif_neg hi,ternaryCharacter_zero,local_zero,Matrix.mul_one,he,
        one_smul,Matrix.UnitaryGroup.one_val,sub_self,norm_zero]
      positivity

end
end AME113Results.CommonParityFamily
