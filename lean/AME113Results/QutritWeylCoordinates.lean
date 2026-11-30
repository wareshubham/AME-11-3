import AME113Results.QutritRootSpectrum

/-! Concrete qutrit Weyl coordinates, with no basis-existence assumptions. -/
namespace AME113Results.QutritWeylCoordinates

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

def finTrit (i : Fin 3) : Trit := i.val

theorem finTrit_injective : Function.Injective finTrit := by
  intro i j h
  apply Fin.ext
  have hh := congrArg ZMod.val h
  simpa [finTrit,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hh

@[simp] theorem ternaryCharacter_finTrit (ζ : ℂ) (i : Fin 3) :
    ternaryCharacter ζ (finTrit i) = ζ^i.val := by
  simp [ternaryCharacter,finTrit,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]

def weyl (ζ : ℂ) (v : Trit × Trit) : QutritMatrix := localWeyl ζ v

theorem weyl_apply (ζ : ℂ) (v : Trit × Trit) (i j : Fin 3) :
    weyl ζ v i j = if finTrit i = finTrit j + v.1 then
      ternaryCharacter ζ (v.2*finTrit j) else 0 := rfl

theorem weyl_zero_shift (ζ : ℂ) (b : Trit) :
    weyl ζ (0,b) = Matrix.diagonal (fun j => ternaryCharacter ζ (b*finTrit j)) := by
  ext i j
  rw [weyl_apply]
  simp only [add_zero,finTrit_injective.eq_iff]
  by_cases hij : i = j <;> simp [hij]

theorem affine_permutation (p : Fin 3 → Fin 3) (hp : Function.Injective p) :
    ∃ c b : Trit, b ≠ 0 ∧ ∀ j, finTrit (p j) = c+b*finTrit j := by
  have h : ∀ p : Fin 3 → Fin 3, Function.Injective p →
      ∃ c b : Trit, b ≠ 0 ∧ ∀ j, finTrit (p j) = c+b*finTrit j := by
    decide +kernel
  exact h p hp

theorem root_diagonal_eq_weyl {ζ : ℂ} (hζ : ζ^3 = 1)
    (p : Fin 3 → Fin 3) (hp : Function.Injective p) :
    ∃ c b : Trit, b ≠ 0 ∧
      Matrix.diagonal (fun j => ζ^(p j).val) =
        (ternaryCharacter ζ c) • weyl ζ (0,b) := by
  obtain ⟨c,b,hb,hp⟩ := affine_permutation p hp
  refine ⟨c,b,hb,?_⟩
  rw [weyl_zero_shift,← Matrix.diagonal_smul]
  congr 1
  funext j
  change ζ^(p j).val = ternaryCharacter ζ c * ternaryCharacter ζ (b*finTrit j)
  rw [← ternaryCharacter_add hζ,← hp j,ternaryCharacter_finTrit]

end
end AME113Results.QutritWeylCoordinates
