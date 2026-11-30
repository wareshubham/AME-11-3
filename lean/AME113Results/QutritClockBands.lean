import AME113Results.QutritWeylCoordinates

/-! Exact projective-commutator control of the three cyclic matrix bands. -/
namespace AME113Results.QutritClockBands

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

def band (q : Trit) (W : QutritMatrix) : QutritMatrix :=
  fun i j => if finTrit i = finTrit j+q then W i j else 0

theorem band_zero (W : QutritMatrix) : band 0 W = Matrix.diagonal (fun j => W j j) := by
  ext i j
  simp only [band,add_zero,finTrit_injective.eq_iff]
  by_cases hij : i = j <;> simp [hij]

theorem character_separation {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (a b : Trit) (hab : a ≠ b) :
    ‖ternaryCharacter ζ a-ternaryCharacter ζ b‖^2 = 3 := by
  let i : Fin 3 := ⟨a.val,ZMod.val_lt a⟩
  let j : Fin 3 := ⟨b.val,ZMod.val_lt b⟩
  exact cube_root_separation hζ i j (fun h =>
    hab ((ZMod.val_injective 3) (congrArg Fin.val h)))

theorem clock_commutator_entry (ζ : ℂ) (W : QutritMatrix) (q : Trit) (i j : Fin 3) :
    (clock ζ*W-(ternaryCharacter ζ q) • (W*clock ζ)) i j =
      (ζ^i.val-ternaryCharacter ζ q*ζ^j.val)*W i j := by
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,clock,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem clock_commutator_frob {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (W : QutritMatrix) (q : Trit) :
    frobSq (clock ζ*W-(ternaryCharacter ζ q) • (W*clock ζ)) =
      3*frobSq (W-band q W) := by
  have he (i j : Fin 3) :
      ‖(clock ζ*W-(ternaryCharacter ζ q) • (W*clock ζ)) i j‖^2 =
        3*‖(W-band q W) i j‖^2 := by
    rw [clock_commutator_entry]
    have hz : ζ^i.val-ternaryCharacter ζ q*ζ^j.val =
        ternaryCharacter ζ (finTrit i)-ternaryCharacter ζ (finTrit j+q) := by
      rw [ternaryCharacter_add hζ.pow_eq_one]
      simp only [ternaryCharacter_finTrit]
      ring
    rw [hz]
    by_cases hij : finTrit i = finTrit j+q
    · simp [band,hij]
    · rw [norm_mul,mul_pow,character_separation hζ _ _ hij]
      simp [band,hij]
  simp only [frobSq,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j

theorem band_error {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (W : QutritMatrix) (q : Trit) {μ : ℝ} (hμ : 0 ≤ μ)
    (hcomm : ‖clock ζ*W-(ternaryCharacter ζ q) • (W*clock ζ)‖ ≤ μ) :
    frobSq (W-band q W) ≤ μ^2 ∧ ‖W-band q W‖ ≤ μ := by
  have hf := frobSq_le_three_opNorm_sq
    (clock ζ*W-(ternaryCharacter ζ q) • (W*clock ζ))
  rw [clock_commutator_frob hζ] at hf
  have hs := (sq_le_sq₀ (norm_nonneg _) hμ).mpr hcomm
  have hb : frobSq (W-band q W) ≤ μ^2 := by nlinarith
  exact ⟨hb,opNorm_le_of_frobSq_le _ μ hμ hb⟩

end
end AME113Results.QutritClockBands
