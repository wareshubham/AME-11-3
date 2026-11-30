import AME113Results.WeylSectorLowerBound
import AME113Results.AMEWeylCumulative
import AME113Results.PauliSupportRecurrence

/-! Actual AME Weyl Parseval bounds force the rank caps of every shortened label space. -/

namespace AME113Results.PhysicalPauliRankCaps

open OpenQuantumProblem35 PauliShortening ParentWeylSupport AMEWeylCumulative
open WeylSectorLowerBound FourierRobustDensity Finset
open scoped BigOperators Matrix

noncomputable section

/-- A uniform physical expectation lower bound limits the rank of each
actual shortened subgroup by the exact AME subsystem Parseval budget. -/
theorem shortened_rank_le_of_large_expectations {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (L : Submodule Trit (PauliLabel 11))
    (hlarge : ∀ u ∈ L, (3/4 : ℝ) ≤ ‖expectation ψ (weylMatrix ζ u)‖)
    (S : Finset (Fin 11)) : Module.finrank Trit (shortened L S) ≤ 2*S.card-11 := by
  classical
  let K := shortened L S
  let f : PauliLabel 11 → ℝ := fun u => ‖expectation ψ (weylMatrix ζ u)‖^2
  let F : Finset (PauliLabel 11) := univ.filter fun u => u ∈ K
  let G : Finset (PauliLabel 11) := univ.filter fun u => labelSupport u ⊆ S
  have hFG : F ⊆ G := by
    intro u hu
    have hK : u ∈ K := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨mem_univ _,(support_subset_iff u S).mpr hK.2⟩
  have hsum : (∑ u : K, f u) = ∑ u ∈ F, f u :=
    (sum_subtype F (by intro u; simp [F]) f).symm
  have hupper : (∑ u : K, f u) ≤ (3 : ℝ)^(2*S.card-11) := by
    rw [hsum]
    calc
      _ ≤ ∑ u ∈ G, f u := sum_le_sum_of_subset_of_nonneg hFG (fun u _ _ => sq_nonneg _)
      _ = _ := physical_cumulative_mass hψ hζ S
  have hlower : (Fintype.card K : ℝ)*(3/4 : ℝ)^2 ≤ ∑ u : K, f u := by
    calc
      _ = ∑ _u : K, (3/4 : ℝ)^2 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro u _
        exact (sq_le_sq₀ (by norm_num : (0:ℝ)≤3/4) (norm_nonneg _)).mpr (hlarge u u.property.1)
  rw [Module.card_eq_pow_finrank (K := Trit),ZMod.card] at hlower
  push_cast at hlower
  have hbound := hlower.trans hupper
  by_contra hnot
  have hr : 2*S.card-11+1 ≤ Module.finrank Trit K := by dsimp only [K]; omega
  have hp : (3 : ℝ)^(2*S.card-11+1) ≤ (3 : ℝ)^(Module.finrank Trit K) :=
    pow_le_pow_right₀ (by norm_num) hr
  have hpos : (0 : ℝ) < 3^(2*S.card-11) := by positivity
  rw [pow_succ] at hp
  nlinarith

/-- A physically large common sector and the actual global rank bound give
precisely the shortening caps consumed by the checked support recurrence. -/
theorem rankCapped_of_sector_mass {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {L : Submodule Trit (PauliLabel 11)}
    (hL : IsIsotropic L) (hrank : Module.finrank Trit L ≤ 8) (c : L → ℂ)
    (hmass : (7/8 : ℝ) ≤ ‖(weylSector ζ L c).starProjection ψ‖^2) : RankCapped L := by
  intro S
  apply le_min
  · exact (Submodule.finrank_mono (shortened_le L S)).trans hrank
  · apply shortened_rank_le_of_large_expectations hψ hζ L
    intro u hu
    exact expectation_norm_ge_three_quarters hζ.pow_eq_one hL c ψ hψ.1 hmass ⟨u,hu⟩

end
end AME113Results.PhysicalPauliRankCaps
