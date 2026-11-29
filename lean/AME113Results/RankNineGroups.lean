import AME113Results.RankNineLogical
import AME113Results.SectorCoordinates
import AME113Results.WeylSectors

namespace AME113Results.RankNine

open OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

/-- Coordinates in a commuting subgroup using its first two recorded directions. -/
def groupSpanMap (g : Group) : (Trit × Trit) →ₗ[Trit] PauliLabel 2 where
  toFun p := p.1 • logicalLabel ((groups[g.val]!)[0]!) + p.2 • logicalLabel ((groups[g.val]!)[1]!)
  map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  map_smul' := by intro a x; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    smul_add, mul_smul, RingHom.id_apply]

set_option maxHeartbeats 0 in
theorem groupSpanMap_injective : ∀ g : Group, ∀ x y : Trit × Trit,
    groupSpanMap g x = groupSpanMap g y → x = y := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem groupSpanMap_isotropic : ∀ g : Group, ∀ x y : Trit × Trit,
    commutation (groupSpanMap g x) (groupSpanMap g y) = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem nonzero_groupSpanMap_has_direction : ∀ g : Group, ∀ x : Trit × Trit, x ≠ 0 →
    ∃ v : Direction, incident g v = true ∧
      (groupSpanMap g x = logicalLabel v ∨ groupSpanMap g x = -logicalLabel v) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem logicalLabel_in_groupSpanMap : ∀ g : Group, ∀ v : Direction, incident g v = true →
    ∃ p : Trit × Trit, groupSpanMap g p = logicalLabel v := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem ternary_plane_span : ∀ x y : Trit × Trit, x ≠ 0 → y ≠ 0 → y ≠ x → y ≠ -x →
    ∀ z : Trit × Trit, ∃ a b : Trit, z = a • x + b • y := by
  decide +kernel

/-- Two distinct directions in a group span it. For a third direction
different from the first, its coefficient on the second is nonzero. -/
theorem logicalLabel_two_direction_span (g : Group) {u v w : Direction}
    (hu : incident g u = true) (hv : incident g v = true) (hw : incident g w = true)
    (hvu : v ≠ u) (hwu : w ≠ u) :
    ∃ a b : Trit, b ≠ 0 ∧ logicalLabel w = a • logicalLabel u + b • logicalLabel v := by
  obtain ⟨x, hx⟩ := logicalLabel_in_groupSpanMap g u hu
  obtain ⟨y, hy⟩ := logicalLabel_in_groupSpanMap g v hv
  obtain ⟨z, hz⟩ := logicalLabel_in_groupSpanMap g w hw
  have hx0 : x ≠ 0 := by intro h; exact logicalLabel_ne_zero u (by simp [h] at hx; exact hx.symm)
  have hy0 : y ≠ 0 := by intro h; exact logicalLabel_ne_zero v (by simp [h] at hy; exact hy.symm)
  have hyx : y ≠ x := by
    intro h
    rw [h, hx] at hy
    exact (logicalLabel_ne_signed_of_ne hvu).1 hy.symm
  have hyxn : y ≠ -x := by
    intro h
    rw [h, map_neg, hx] at hy
    exact (logicalLabel_ne_signed_of_ne hvu).2 hy.symm
  obtain ⟨a,b,hab⟩ := ternary_plane_span x y hx0 hy0 hyx hyxn z
  have h := congrArg (groupSpanMap g) hab
  rw [hz, map_add, map_smul, map_smul, hx, hy] at h
  refine ⟨a,b,?_,h⟩
  intro hb
  rw [hb, zero_smul, add_zero] at h
  have hs : a = 0 ∨ a = 1 ∨ a = -1 := (show ∀ a : Trit, a = 0 ∨ a = 1 ∨ a = -1 by decide) a
  rcases hs with rfl | rfl | rfl
  · exact logicalLabel_ne_zero w (by simpa only [zero_smul] using h)
  · exact (logicalLabel_ne_signed_of_ne hwu).1 (by simpa only [one_smul] using h)
  · exact (logicalLabel_ne_signed_of_ne hwu).2 (by simpa only [neg_smul, one_smul] using h)

def slopeLabel (u v : Direction) (s : Trit) : PauliLabel 2 := (-s) • logicalLabel u + logicalLabel v

private theorem logicalLabel_ne_smul {u v : Direction} (hne : v ≠ u) (a : Trit) :
    logicalLabel v ≠ a • logicalLabel u := by
  have h : a = 0 ∨ a = 1 ∨ a = -1 := (show ∀ a : Trit, a = 0 ∨ a = 1 ∨ a = -1 by decide) a
  rcases h with rfl | rfl | rfl
  · simpa only [zero_smul] using logicalLabel_ne_zero v
  · simpa only [one_smul] using (logicalLabel_ne_signed_of_ne hne).1
  · simpa only [neg_smul, one_smul] using (logicalLabel_ne_signed_of_ne hne).2

theorem slopeLabel_has_direction (g : Group) {u v : Direction}
    (hu : incident g u = true) (hv : incident g v = true) (hne : v ≠ u) (s : Trit) :
    ∃ w, incident g w = true ∧ (slopeLabel u v s = logicalLabel w ∨ slopeLabel u v s = -logicalLabel w) := by
  obtain ⟨x,hx⟩ := logicalLabel_in_groupSpanMap g u hu
  obtain ⟨y,hy⟩ := logicalLabel_in_groupSpanMap g v hv
  let p := (-s) • x + y
  have hmap : groupSpanMap g p = slopeLabel u v s := by rw [show p = (-s) • x+y from rfl, map_add, map_smul, hx, hy, slopeLabel]
  have hp : p ≠ 0 := by
    intro h
    rw [h, map_zero] at hmap
    unfold slopeLabel at hmap
    have he := (eq_neg_of_add_eq_zero_right hmap.symm)
    rw [neg_smul, neg_neg] at he
    exact logicalLabel_ne_smul hne _ he
  simpa only [hmap] using nonzero_groupSpanMap_has_direction g p hp

theorem logicalLabel_has_slope (g : Group) {u v w : Direction}
    (hu : incident g u = true) (hv : incident g v = true) (hw : incident g w = true)
    (hvu : v ≠ u) (hwu : w ≠ u) :
    ∃ s : Trit, slopeLabel u v s = logicalLabel w ∨ slopeLabel u v s = -logicalLabel w := by
  obtain ⟨a,b,hb,hab⟩ := logicalLabel_two_direction_span g hu hv hw hvu hwu
  have h : b = 1 ∨ b = -1 := (show ∀ a : Trit, a ≠ 0 → a = 1 ∨ a = -1 by decide) b hb
  rcases h with rfl | rfl
  · exact ⟨-a, Or.inl (by rw [slopeLabel, neg_neg, hab, one_smul])⟩
  · exact ⟨a, Or.inr (by rw [slopeLabel, hab, neg_add, neg_smul, neg_smul, one_smul, neg_neg])⟩

/-- Each maximal logical commuting subgroup has a low-weight physical
representative outside the stabilizer when the stabilizer has distance six. -/
theorem low_weight_in_each_logical_group (hD : DanielsenDistanceBound)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 9)
    (hno : ∀ u ∈ L, u ≠ 0 → 5 < pauliWeight u)
    (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L)
    (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
    (hE : ∀ a u, (E (a,u)).val = (rep u).val + a.val)
    (hc : ∀ u v, commutation (rep u).val (rep v).val = commutation u v)
    (g : Group) : ∃ v : Direction, incident g v = true ∧
      ∃ b : L, ∃ u : PauliLabel 2, (u = logicalLabel v ∨ u = -logicalLabel v) ∧
        (rep u).val + b.val ≠ 0 ∧ pauliWeight ((rep u).val + b.val) ≤ 5 := by
  let M : (L × (Trit × Trit)) →ₗ[Trit] PauliLabel 11 := L.subtype.coprod
    ((pauliCentralizer L).subtype.comp (rep.comp (groupSpanMap g)))
  have hM (p : L × (Trit × Trit)) : M p = (rep (groupSpanMap g p.2)).val + p.1.val :=
    add_comm _ _
  have him : Function.Injective M := by
    intro p q h
    rw [hM p, hM q, ← hE p.1, ← hE q.1] at h
    have he := E.injective (Subtype.ext h)
    have hfst : p.1 = q.1 := congrArg (fun a : L × PauliLabel 2 => a.1) he
    have hsnd : groupSpanMap g p.2 = groupSpanMap g q.2 :=
      congrArg (fun a : L × PauliLabel 2 => a.2) he
    exact Prod.ext hfst (groupSpanMap_injective g _ _ hsnd)
  have hdM : Module.finrank Trit M.range = 11 := by
    rw [LinearMap.finrank_range_of_inj him, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, hd]
  have hIso : IsIsotropic M.range := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [hM, hM, ← pauliForm_apply]
    simp only [map_add, LinearMap.add_apply, pauliForm_apply, hc, groupSpanMap_isotropic,
      hL _ p.1.property _ q.1.property, zero_add, add_zero]
    have hp := mem_pauliCentralizer.mp (rep (groupSpanMap g p.2)).property _ q.1.property
    have hq := mem_pauliCentralizer.mp (rep (groupSpanMap g q.2)).property _ p.1.property
    have hq' := pauliForm_isRefl 11 _ _ hq
    rw [pauliForm_apply] at hq'
    simp only [hp, hq', add_zero]
  obtain ⟨u, ⟨p,rfl⟩, hu0, hwt⟩ := hD _ hdM hIso
  have hp : p.2 ≠ 0 := by
    intro hz
    rw [hM, hz, map_zero, map_zero, Submodule.coe_zero, zero_add] at hu0 hwt
    exact (not_lt_of_ge hwt) (hno _ p.1.property hu0)
  obtain ⟨v, hv, h⟩ := nonzero_groupSpanMap_has_direction g p.2 hp
  rw [hM] at hu0 hwt
  exact ⟨v, hv, p.1, groupSpanMap g p.2, h, hu0, hwt⟩

/-- Every logical commuting subgroup contains a direction whose projected
physical expectation is bounded by the leakage ratio. -/
theorem physical_small_direction_in_each_group (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 9)
    (hno : ∀ u ∈ L, u ≠ 0 → 5 < pauliWeight u)
    (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L)
    (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
    (hE : ∀ a u, (E (a,u)).val = (rep u).val + a.val)
    (hc : ∀ u v, commutation (rep u).val (rep v).val = commutation u v)
    (c : L → ℂ) (φ : StateVector 11 3) (hφ : ∑ x : Config 11 3, ‖φ x‖^2 = 1)
    (hm : φ ∈ weylSector ζ L c)
    (hP : 0 < ‖(weylSector ζ L c).starProjection ψ‖^2)
    (hscale : (‖(weylSector ζ L c).starProjection ψ‖ : ℂ) • φ =
      (weylSector ζ L c).starProjection ψ) (g : Group) :
    ∃ v : Direction, incident g v = true ∧ physicalWeight ζ rep φ v ≤
      (‖ψ - (weylSector ζ L c).starProjection ψ‖^2 / ‖(weylSector ζ L c).starProjection ψ‖^2)^2 := by
  obtain ⟨v, hv, b, u, hu, hnon, hwt⟩ := low_weight_in_each_logical_group hD hL hd hno rep E hE hc g
  have h := ame_weylSector_expectation_le_leakage hψ hζ c φ hP hscale
    ((pauliCentralizer L).add_mem (rep u).property (le_pauliCentralizer hL b.property)) hnon hwt
  rw [weyl_expectation_norm_add_eigenlabel hζ.pow_eq_one φ hφ _ _ (weylSector_eigenvector hm b)] at h
  refine ⟨v, hv, ?_⟩
  rcases hu with rfl | rfl
  · exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · rw [map_neg, Submodule.coe_neg, weyl_expectation_norm_neg hζ.pow_eq_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- In a rank-nine sector of mass at least `274 / 275`, physical dephasing
and the forced small directions require a subgroup exceeding the proposed
quantum cap. The measurement argument must rule out this excess. -/
theorem large_sector_exceeds_some_subgroup_cap_at_sharper_threshold (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 9)
    (c : L → ℂ) (hmass : 274/275 ≤ ‖(weylSector ζ L c).starProjection ψ‖^2) :
    let P := (weylSector ζ L c).starProjection ψ
    let ε := ‖ψ-P‖^2 / ‖P‖^2
    ∃ (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L) (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
      (φ : StateVector 11 3) (g : Group),
      ‖φ‖ = 1 ∧ φ ∈ weylSector ζ L c ∧
      (∀ a u, (E (a,u)).val = (rep u).val + a.val) ∧
      (∀ u v, commutation (rep u).val (rep v).val = commutation u v) ∧
      (∀ g' : Group, ∃ v, incident g' v = true ∧ physicalWeight ζ rep φ v ≤ ε^2) ∧
      rankNineSubgroupBound ε < ∑ v with incident g v = true, physicalWeight ζ rep φ v := by
  classical
  dsimp only
  let P := (weylSector ζ L c).starProjection ψ
  let ε := ‖ψ-P‖^2 / ‖P‖^2
  change 274/275 ≤ ‖P‖^2 at hmass
  have hP : 0 < ‖P‖^2 := lt_of_lt_of_le (by norm_num) hmass
  have hPn : P ≠ 0 := fun h => by simp [h] at hP
  obtain ⟨φ, hm, hφ, hscale⟩ := weylSector_normalized_projection c ψ hPn
  by_cases hlow : ∃ u ∈ L, u ≠ 0 ∧ pauliWeight u ≤ 5
  · obtain ⟨u, hu, hnu, hwt⟩ := hlow
    have h := ame_low_weight_eigenvector_overlap_le hψ hζ hnu hwt φ hφ
      (weylSector_eigenvector hm ⟨u,hu⟩)
    rw [weylSector_projection_overlap c ψ φ hφ hm hscale] at h
    change ‖P‖^2 ≤ _ at h
    linarith
  push Not at hlow
  have hε₀ : 0 ≤ ε := div_nonneg (sq_nonneg _) hP.le
  have hε : ε ≤ 1/274 := by
    apply (div_le_iff₀ hP).mpr
    have h := weylSector_projection_norm_split (ζ := ζ) c ψ
    change ‖P‖^2 + ‖ψ-P‖^2 = ‖ψ‖^2 at h
    have hψn : ‖ψ‖^2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), AME113.sum_normSq_eq_one hψ]
    rw [hψn] at h
    linarith
  have hnorm : (∑ x : Config 11 3, ‖φ x‖^2) = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), hφ, one_pow]
  obtain ⟨rep, E, hE, hc⟩ := two_qutrit_sector_coordinates L hL (by rw [hd])
  obtain ⟨htotal, hdephase⟩ := physical_weight_identities hζ hd φ hnorm
    (fun a => ⟨c a, weylSector_eigenvector hm a⟩) rep E hE hc
  have hsmall (g : Group) : ∃ v, incident g v = true ∧ physicalWeight ζ rep φ v ≤ ε^2 :=
    physical_small_direction_in_each_group hD hψ hζ hL hd hlow rep E hE hc c φ hnorm hm hP hscale g
  have hex : ∃ g : Group, rankNineSubgroupBound ε < ∑ v with incident g v = true, physicalWeight ζ rep φ v := by
    by_contra h
    push Not at h
    exact purity_contradiction_of_hitting_at_sharper_threshold _ ε hε₀ hε htotal hsmall h hdephase
  obtain ⟨g, hg⟩ := hex
  exact ⟨rep, E, φ, g, hφ, hm, hE, hc, hsmall, hg⟩

theorem large_sector_exceeds_some_subgroup_cap (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 9)
    (c : L → ℂ) (hmass : 425/426 ≤ ‖(weylSector ζ L c).starProjection ψ‖^2) :
    let P := (weylSector ζ L c).starProjection ψ
    let ε := ‖ψ-P‖^2 / ‖P‖^2
    ∃ (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L) (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
      (φ : StateVector 11 3) (g : Group),
      ‖φ‖ = 1 ∧ φ ∈ weylSector ζ L c ∧
      (∀ a u, (E (a,u)).val = (rep u).val + a.val) ∧
      (∀ u v, commutation (rep u).val (rep v).val = commutation u v) ∧
      (∀ g' : Group, ∃ v, incident g' v = true ∧ physicalWeight ζ rep φ v ≤ ε^2) ∧
      rankNineSubgroupBound ε < ∑ v with incident g v = true, physicalWeight ζ rep φ v :=
  large_sector_exceeds_some_subgroup_cap_at_sharper_threshold hD hψ hζ hL hd c
    (le_trans (by norm_num) hmass)

end AME113Results.RankNine
