import AME113Results.LogicalJointTable
import AME113Results.RankNineConditioning

namespace AME113Results.RankNine

open Finset OpenQuantumProblem35 LogicalLine
open scoped BigOperators Matrix InnerProductSpace

private theorem finEquiv_apply (i : Fin 3) : ZMod.finEquiv 3 i = (i.val : Trit) := by
  apply ZMod.val_injective 3
  change i.val = (i.val : Trit).val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

private theorem sum_finToTrit {R : Type*} [AddCommMonoid R] (f : Trit → R) :
    (∑ a : Fin 3, f (a.val : Trit)) = ∑ a : Trit, f a := by
  have h := Equiv.sum_comp (ZMod.finEquiv 3).toEquiv f
  change (∑ a : Fin 3, f (ZMod.finEquiv 3 a)) = _ at h
  simpa only [finEquiv_apply] using h

private theorem directions_eq_of_signed {u v : Direction} {w : PauliLabel 2}
    (hu : w = logicalLabel u ∨ w = -logicalLabel u)
    (hv : w = logicalLabel v ∨ w = -logicalLabel v) : u = v := by
  by_contra hn
  obtain ⟨hn₁, hn₂⟩ := logicalLabel_ne_signed_of_ne hn
  rcases hu with h | h <;> rcases hv with h' | h'
  · exact hn₁ (h.symm.trans h')
  · exact hn₂ (h.symm.trans h')
  · exact hn₂ (by simpa only [neg_neg] using congrArg Neg.neg (h.symm.trans h'))
  · exact hn₁ (neg_injective (h.symm.trans h'))

set_option maxHeartbeats 1200000 in
/-- The physical commuting measurement table satisfies the rescaled sharp
purity cap whenever the logical directions contain one small modulus in each subgroup. -/
theorem physical_subgroup_weight_le {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hd : Module.finrank Trit L = 9)
    (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L)
    (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
    (hE : ∀ a u, (E (a,u)).val = (rep u).val + a.val)
    (hcomm : ∀ u v, commutation (rep u).val (rep v).val = commutation u v)
    (c : L → ℂ) (φ : StateVector 11 3) (hφ : ‖φ‖ = 1) (hsec : φ ∈ weylSector ζ L c)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ∀ g : Group, ∃ v, incident g v = true ∧ physicalWeight ζ rep φ v ≤ ε^2)
    (g : Group) : ∑ v with incident g v = true, physicalWeight ζ rep φ v ≤ rankNineSubgroupBound ε := by
  classical
  obtain ⟨u, hu, hpu⟩ := hsmall g
  let s := (univ : Finset Direction).filter (fun v => incident g v = true)
  have hu' : u ∈ s := mem_filter.mpr ⟨mem_univ _,hu⟩
  have hs' : (s.erase u).Nonempty := by
    rw [← card_pos, card_erase_of_mem hu']
    exact (show 0 < 4 - 1 by decide).trans_eq (by rw [subgroup_degree])
  obtain ⟨v, hv'⟩ := hs'
  have hvu := ne_of_mem_erase hv'
  have hv := (mem_filter.mp (mem_of_mem_erase hv')).2
  let x := (rep (logicalLabel u)).val
  let y := (rep (logicalLabel v)).val
  let U := symmetricWeyl ζ x
  let V := symmetricWeyl ζ y
  have hx_y : commutation x y = 0 := by
    dsimp only [x,y]
    rw [hcomm]
    exact (commute_of_code v u).mp (group_directions_commute g v u hv hu)
  have hUV : Commute U V := symmetricWeyl_commute hζ.pow_eq_one hx_y
  have hU3 := symmetricWeyl_pow_three hζ.pow_eq_one x
  have hV3 := symmetricWeyl_pow_three hζ.pow_eq_one y
  have hUU := symmetricWeyl_unitary hζ.pow_eq_one x
  have hVV := symmetricWeyl_unitary hζ.pow_eq_one y
  let p := commutingOutcomeMass ζ U V φ
  let table := jointTable p
  have ht : ∑ j, table j = 1 := by
    rw [sum_jointTable]
    simp_rw [p, sum_commutingOutcomeMass_row hζ U V hV3 hVV,
      sum_ternaryOutcomeMass hζ U hU3 hUU, hφ, one_pow]
  have hr₀ : ‖expectation φ U‖ ≤ ε := by
    rw [symmetricWeyl_expectation_norm hζ.pow_eq_one]
    exact (sq_le_sq₀ (norm_nonneg _) hε).mp hpu
  have hr (r : Row) : |rowSum table r - 1/3| ≤ 2*ε/3 := by
    rw [jointTable_rowSum, sum_commutingOutcomeMass_row hζ U V hV3 hVV]
    have h := ternaryOutcomeMass_deviation hζ U hU3 hUU φ hφ (r.val : Trit)
    linarith
  let W (a : Trit) := symmetricWeyl ζ (rep (slopeLabel u v a)).val
  have hW (a : Trit) : W a = U^(-a).val * V := by
    dsimp only [W,U,V]
    rw [symmetricWeyl_pow hζ.pow_eq_one, ZMod.natCast_zmod_val,
      symmetricWeyl_mul_of_commutation_zero hζ.pow_eq_one]
    · rw [slopeLabel, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul]
    · rw [← pauliForm_apply, map_smul, LinearMap.smul_apply, pauliForm_apply, hx_y, smul_zero]
  have hmeas (a : Trit) : lineDistribution p a = ternaryOutcomeMass ζ (W a) φ :=
    lineDistribution_of_commutingOutcomeMass hζ U V (W a) hU3 hV3
      (symmetricWeyl_pow_three hζ.pow_eq_one _) hUU hVV (symmetricWeyl_unitary hζ.pow_eq_one _)
      hUV φ a (hW a)
  have hline (b : Boundary) (hb : 9 ≤ b.val) : boundarySum table b ≤ 1/2+ε := by
    obtain ⟨a,t,he⟩ := jointTable_boundarySum p b hb
    rw [he, hmeas]
    obtain ⟨v', _, hv'⟩ := slopeLabel_has_direction g hu hv hvu a
    change ternaryOutcomeMass ζ (symmetricWeyl ζ (rep (slopeLabel u v a)).val) φ t ≤ _
    rcases hv' with h | h
    · rw [h]
      exact outcome_mass_le_of_small_directions hζ hd rep E hE hcomm c φ hφ hsec ε hε hsmall v' t
    · rw [h, map_neg, Submodule.coe_neg, symmetricWeyl_outcomeMass_neg hζ]
      exact outcome_mass_le_of_small_directions hζ hd rep E hE hcomm c φ hφ hsec ε hε hsmall v' (-t)
  have htab := nonRowWeight_le table ε hε (fun j => sq_nonneg _) ht hr hline
  have hF (a : Fin 3) : ternaryFourier ζ (lineMass table a 0) (lineMass table a 1) (lineMass table a 2) =
      expectation φ (W (a.val : Trit)) := by
    simp only [table, jointTable_lineMass, hmeas]
    let q := ternaryOutcomeMass ζ (W (a.val : Trit)) φ
    change ternaryFourier ζ (q 0) (q 1) (q 2) = _
    rw [← sum_ternary_fourier ζ (ternaryOutcomeMass ζ (W (a.val : Trit)) φ)]
    have h := ternaryOutcomeMass_fourier hζ (W (a.val : Trit))
      (symmetricWeyl_pow_three hζ.pow_eq_one _) (symmetricWeyl_unitary hζ.pow_eq_one _) φ 1
    simpa only [pow_one] using h
  rw [nonRowWeight_eq_fourier table ht hζ] at htab
  simp only [hF] at htab
  have htab' : (∑ a : Trit, ‖expectation φ (W a)‖^2) ≤ (7/16) * (1+6*ε)^2 := by
    rwa [sum_finToTrit (fun a => ‖expectation φ (W a)‖^2)] at htab
  let other := s.erase u
  have hex (w : Direction) (hw : w ∈ other) :
      ∃ a : Trit, slopeLabel u v a = logicalLabel w ∨ slopeLabel u v a = -logicalLabel w :=
    logicalLabel_has_slope g hu hv (mem_filter.mp (mem_of_mem_erase hw)).2 hvu (ne_of_mem_erase hw)
  let f (w : Direction) : Trit := if h : w ∈ other then (hex w h).choose else 0
  have hf (w : Direction) (hw : w ∈ other) :
      slopeLabel u v (f w) = logicalLabel w ∨ slopeLabel u v (f w) = -logicalLabel w := by
    simp only [f, dif_pos hw]
    exact (hex w hw).choose_spec
  have hfi : Set.InjOn f other := by
    intro w hw z hz hfz
    have hh := hf z hz
    rw [← hfz] at hh
    exact directions_eq_of_signed (hf w hw) hh
  have hw (w : Direction) (hw : w ∈ other) : physicalWeight ζ rep φ w = ‖expectation φ (W (f w))‖^2 := by
    dsimp only [W, physicalWeight]
    rw [symmetricWeyl_expectation_norm hζ.pow_eq_one]
    rcases hf w hw with h | h
    · rw [h]
    · rw [h, map_neg, Submodule.coe_neg, weyl_expectation_norm_neg hζ.pow_eq_one]
  have hother : (∑ w ∈ other, physicalWeight ζ rep φ w) ≤ (7/16)*(1+6*ε)^2 := by
    calc
      _ = ∑ a ∈ other.image f, ‖expectation φ (W a)‖^2 := by
        rw [sum_image hfi]
        exact sum_congr rfl hw
      _ ≤ ∑ a : Trit, ‖expectation φ (W a)‖^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := htab'
  change (∑ w ∈ s, physicalWeight ζ rep φ w) ≤ _
  rw [← sum_erase_add s _ hu']
  unfold rankNineSubgroupBound
  linarith

/-- Under Danielsen's distance classification, every rank-nine joint Pauli
eigenspace receives strictly less than `274 / 275` of an AME state's mass. -/
theorem ame_rankNine_sector_mass_lt_sharper (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 9)
    (c : L → ℂ) : ‖(weylSector ζ L c).starProjection ψ‖^2 < 274/275 := by
  apply lt_of_not_ge
  intro hmass
  obtain ⟨rep, E, φ, g, hφ, hm, hE, hc, hsmall, hlarge⟩ :=
    large_sector_exceeds_some_subgroup_cap_at_sharper_threshold hD hψ hζ hL hd c hmass
  let P := (weylSector ζ L c).starProjection ψ
  let ε := ‖ψ-P‖^2 / ‖P‖^2
  have hε : 0 ≤ ε := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact (not_lt_of_ge (physical_subgroup_weight_le hζ hd rep E hE hc c φ hφ hm ε hε hsmall g)) hlarge

/-- The original `425 / 426` bound follows from the sharper sector bound. -/
theorem ame_rankNine_sector_mass_lt (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 9)
    (c : L → ℂ) : ‖(weylSector ζ L c).starProjection ψ‖^2 < 425/426 :=
  (ame_rankNine_sector_mass_lt_sharper hD hψ hζ hL hd c).trans (by norm_num)

/-- In particular no AME(11,3) state lies in a nine-generator joint Pauli eigenspace. -/
theorem ame_not_mem_rankNine_sector (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 9)
    (c : L → ℂ) : ψ ∉ weylSector ζ L c := by
  intro hmem
  have hp := (weylSector ζ L c).eq_starProjection_of_mem_of_inner_eq_zero hmem
    (by intro w _; rw [sub_self, inner_zero_left])
  have hn : ‖ψ‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), AME113.sum_normSq_eq_one hψ]
  have h := ame_rankNine_sector_mass_lt hD hψ hζ hL hd c
  rw [hp, hn] at h
  norm_num at h

end AME113Results.RankNine
