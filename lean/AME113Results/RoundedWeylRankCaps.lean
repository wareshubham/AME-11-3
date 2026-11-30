import AME113Results.WeylSectorMass
import AME113Results.WeylGeneratorSelection
import AME113Results.PhysicalPauliRankCaps
import AME113Results.NCRoundingConstants
import AME113Results.RankNineJoint

/-! The actual rounded Weyl errors force every required physical rank cap. -/

namespace AME113Results.RoundedWeylRankCaps

open OpenQuantumProblem35 ApproximateWeylIsotropy WeylGeneratorSelection WeylSectorMass
open ProductUnitaryAlgebra PhysicalPauliRankCaps NCRoundingConstants PauliShortening
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The exact rounded error constant forces pairwise isotropy, rank at most
eight, and all shortening rank caps. Every sector mass is constructed from
actual phased Weyl errors of selected original generators. -/
theorem rankCapped_span_of_errors (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ι : Type*} (w : ι → PauliLabel 11) (c : ι → Trit)
    (herr : ∀ i, stateError (phasedUnitary hζ.pow_eq_one (c i) (w i)) ψ ≤ xi) :
    RankCapped (Submodule.span Trit (Set.range w)) := by
  have hc (i j : ι) : commutation (w i) (w j) = 0 :=
    commutation_zero_of_errors hζ ψ hψ.1 (c i) (c j) (w i) (w j)
      xi xi_nonneg four_xi_gap (herr i) (herr j)
  have hiso := span_isotropic w hc
  have hsquared (i : ι) :
      ‖matrixAct (phasedWeyl ζ (c i) (w i)) ψ-ψ‖^2 ≤ xi^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) xi_nonneg).mpr (herr i)
    simpa only [stateError,phasedUnitary_coe,phasedWeyl] using h
  have hrank : Module.finrank Trit (Submodule.span Trit (Set.range w)) ≤ 8 := by
    by_contra hnot
    have h9 : 9 ≤ Module.finrank Trit (Submodule.span Trit (Set.range w)) := by omega
    obtain ⟨s,hs⟩ := exists_nine_original w h9
    have hc9 (i j : Fin 9) : commutation (w (s i)) (w (s j)) = 0 := hc (s i) (s j)
    obtain ⟨eigenvalue,hmass⟩ := sector_mass_from_generators hζ
      (fun i : Fin 9 => w (s i)) (fun i => c (s i)) hc9 ψ hψ.1 xi (fun i => hsquared (s i))
    have hlt := RankNine.ame_rankNine_sector_mass_lt_sharper hD hψ hζ
      (span_isotropic (fun i : Fin 9 => w (s i)) hc9) hs eigenvalue
    norm_num only [Nat.cast_ofNat] at hmass
    rw [nine_mass] at hmass
    exact (not_lt_of_ge hmass) hlt
  obtain ⟨s,_,hspan⟩ := exists_original_basis w
  have hsector := sector_mass_from_generators hζ
    (fun i => w (s i)) (fun i => c (s i)) (fun i j => hc (s i) (s j))
    ψ hψ.1 xi (fun i => hsquared (s i))
  rw [hspan] at hsector
  obtain ⟨eigenvalue,hmass⟩ := hsector
  apply rankCapped_of_sector_mass hψ hζ hiso hrank eigenvalue
  have hreal : (Module.finrank Trit (Submodule.span Trit (Set.range w)) : ℝ) ≤ 11 := by
    exact_mod_cast hrank.trans (by decide : 8 ≤ 11)
  have hbound := mul_le_mul_of_nonneg_right hreal (sq_nonneg xi)
  have hlower := eleven_mass_large
  linarith

end
end AME113Results.RoundedWeylRankCaps
