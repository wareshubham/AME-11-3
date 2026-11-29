import AME113Results.RankNineGroups
import AME113Results.SymmetricWeyl
import AME113Results.LogicalLineRescaling

namespace AME113Results.RankNine

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

private theorem direction_weight_eq_of_eigenline {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L)
    (φ : StateVector 11 3) (hφ : ∑ x : Config 11 3, ‖φ x‖^2 = 1)
    {u v w : Direction} (g : Group)
    (hu : incident g u = true) (hv : incident g v = true) (hw : incident g w = true)
    (hvu : v ≠ u) (hwu : w ≠ u)
    (he : ∀ a : Trit, ∃ c : ℂ, weylMatrix ζ (rep (a • logicalLabel u)).val *ᵥ
      (φ : Config 11 3 → ℂ) = c • (φ : Config 11 3 → ℂ)) :
    physicalWeight ζ rep φ w = physicalWeight ζ rep φ v := by
  obtain ⟨a,b,hb,hab⟩ := logicalLabel_two_direction_span g hu hv hw hvu hwu
  obtain ⟨c,hc⟩ := he a
  have hval : (rep (logicalLabel w)).val = (rep (b • logicalLabel v)).val +
      (rep (a • logicalLabel u)).val := by rw [hab, map_add, Submodule.coe_add, add_comm]
  unfold physicalWeight
  rw [hval, weyl_expectation_norm_add_eigenlabel hζ.pow_eq_one φ hφ _ _ hc]
  have hb' : b = 1 ∨ b = -1 := (show ∀ b : Trit, b ≠ 0 → b = 1 ∨ b = -1 by decide) b hb
  rcases hb' with rfl | rfl
  · rw [one_smul]
  · rw [neg_smul, one_smul, map_neg, Submodule.coe_neg, weyl_expectation_norm_neg hζ.pow_eq_one]

/-- In an eigenstate of a logical direction, the four surviving logical
single-qutrit weights sum to one. Any of the other three directions in
each incident maximal subgroup may be used as the representative. -/
theorem conditioned_weight_sum {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hd : Module.finrank Trit L = 9)
    (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L)
    (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
    (hE : ∀ a u, (E (a,u)).val = (rep u).val + a.val)
    (hcomm : ∀ u v, commutation (rep u).val (rep v).val = commutation u v)
    (φ : StateVector 11 3) (hφ : ∑ x : Config 11 3, ‖φ x‖^2 = 1)
    (heigen : ∀ a : L, ∃ c : ℂ, weylMatrix ζ a.val *ᵥ (φ : Config 11 3 → ℂ) =
      c • (φ : Config 11 3 → ℂ)) (u : Direction) (v : Group → Direction)
    (hv : ∀ g, incident g u = true → incident g (v g) = true ∧ v g ≠ u)
    (he : ∀ a : Trit, ∃ c : ℂ, weylMatrix ζ (rep (a • logicalLabel u)).val *ᵥ
      (φ : Config 11 3 → ℂ) = c • (φ : Config 11 3 → ℂ)) :
    ∑ g with incident g u = true, physicalWeight ζ rep φ (v g) = 1 := by
  classical
  let p := physicalWeight ζ rep φ
  obtain ⟨z, hz⟩ := he 1
  rw [one_smul] at hz
  have hp : p u = 1 := by
    have h := weyl_expectation_norm_add_eigenlabel hζ.pow_eq_one φ hφ 0 _ hz
    rw [zero_add, weyl_expectation_identity, hφ, Complex.ofReal_one, norm_one] at h
    change ‖expectation φ (weylMatrix ζ (rep (logicalLabel u)).val)‖^2 = 1
    rw [h, one_pow]
  have hsub (g : Group) (hg : incident g u = true) :
      (∑ w with incident g w = true, p w) = 1 + 3*p (v g) := by
    let s := (univ : Finset Direction).filter (fun w => incident g w = true)
    have hmem : u ∈ s := mem_filter.mpr ⟨mem_univ _,hg⟩
    have hc : (s.erase u).card = 3 := by rw [card_erase_of_mem hmem, subgroup_degree g]
    change (∑ w ∈ s, p w) = _
    rw [← sum_erase_add s p hmem, hp, add_comm]
    congr 1
    calc
      _ = ∑ _w ∈ s.erase u, p (v g) := sum_congr rfl fun w hw => by
        exact direction_weight_eq_of_eigenline hζ rep φ hφ g hg (hv g hg).1
          (mem_filter.mp (mem_of_mem_erase hw)).2 (hv g hg).2 (ne_of_mem_erase hw) he
      _ = _ := by simp [hc, nsmul_eq_mul]
  have hid := (physical_weight_identities hζ hd φ hφ heigen rep E hE hcomm).2 u
  change (∑ g with incident g u = true, ∑ w with incident g w = true, p w) = 1 + 6*p u at hid
  rw [hp] at hid
  have hsum : (∑ g with incident g u = true, ∑ w with incident g w = true, p w) =
      4 + 3 * ∑ g with incident g u = true, p (v g) := by
    calc
      _ = ∑ g with incident g u = true, (1 + 3*p (v g)) :=
        sum_congr rfl fun g hg => hsub g (mem_filter.mp hg).2
      _ = _ := by simp [sum_add_distrib, ← mul_sum, incidence_degree]
  rw [hsum] at hid
  change (∑ g with incident g u = true, p (v g)) = 1
  linarith

private theorem matrixAct_ternaryProjector_mem_sector {ζ : ℂ} (hζ : ζ^3 = 1)
    {L : Submodule Trit (PauliLabel 11)} {c : L → ℂ} {φ : StateVector 11 3}
    (hφ : φ ∈ weylSector ζ L c) {u : PauliLabel 11} (hu : u ∈ pauliCentralizer L) (j : Trit) :
    matrixAct (ternaryProjector ζ (symmetricWeyl ζ u) j) φ ∈ weylSector ζ L c := by
  apply mem_weylSector.mpr
  intro b
  have h := ternaryProjector_commute hζ
    (symmetricWeyl_commute_weyl hζ (mem_pauliCentralizer.mp hu _ b.property)) j
  rw [matrixAct_mul, ← h.eq, ← matrixAct_mul, mem_weylSector.mp hφ b, matrixAct_smul]

private theorem matrixAct_ternaryProjector_eigenline {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel 11) (φ : StateVector 11 3) (j a : Trit) :
    let v := matrixAct (ternaryProjector ζ (symmetricWeyl ζ u) j) φ
    matrixAct (symmetricWeyl ζ (a • u)) v = ternaryCharacter ζ j ^ a.val • v := by
  dsimp only
  nth_rw 1 [← ZMod.natCast_zmod_val a]
  rw [← symmetricWeyl_pow hζ, matrixAct_mul,
    ternaryProjector_pow_eigen hζ _ (symmetricWeyl_pow_three hζ u), matrixAct_matrix_smul]

/-- If every subgroup has a direction with expectation modulus at most
`ε`, each logical qutrit outcome has mass at most `1/2 + ε`. -/
theorem outcome_mass_le_of_small_directions {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hd : Module.finrank Trit L = 9)
    (rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L)
    (E : (L × PauliLabel 2) ≃ pauliCentralizer L)
    (hE : ∀ a u, (E (a,u)).val = (rep u).val + a.val)
    (hcomm : ∀ u v, commutation (rep u).val (rep v).val = commutation u v)
    (c : L → ℂ) (φ : StateVector 11 3) (hφ : ‖φ‖ = 1) (hsec : φ ∈ weylSector ζ L c)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ∀ g : Group, ∃ v, incident g v = true ∧ physicalWeight ζ rep φ v ≤ ε^2)
    (u : Direction) (j : Trit) : ternaryOutcomeMass ζ (symmetricWeyl ζ (rep (logicalLabel u)).val) φ j ≤ 1/2+ε := by
  classical
  let U := symmetricWeyl ζ (rep (logicalLabel u)).val
  let q := ternaryOutcomeMass ζ U φ
  have hU3 := symmetricWeyl_pow_three hζ.pow_eq_one (rep (logicalLabel u)).val
  have hUU := symmetricWeyl_unitary hζ.pow_eq_one (rep (logicalLabel u)).val
  have hs : (∑ i : Trit, q i) = 1 := by rw [sum_ternaryOutcomeMass hζ U hU3 hUU, hφ, one_pow]
  change q j ≤ _
  by_cases hsmallU : physicalWeight ζ rep φ u ≤ ε^2
  · have hnorm : ‖expectation φ U‖ ≤ ε := by
      rw [symmetricWeyl_expectation_norm hζ.pow_eq_one]
      exact (sq_le_sq₀ (norm_nonneg _) hε).mp hsmallU
    have hdev := (abs_le.mp (ternaryOutcomeMass_deviation hζ U hU3 hUU φ hφ j)).2
    change q j - 1/3 ≤ (2/3)*‖expectation φ U‖ at hdev
    linarith
  choose v hv using hsmall
  have hchoose (g : Group) : v g ≠ u := by
    intro he
    exact hsmallU (he ▸ (hv g).2)
  let S := (univ : Finset Group).filter (fun g => incident g u = true)
  let G := {g : Group // g ∈ S}
  let P (i : Trit) := ternaryProjector ζ U i
  let χ (i : Trit) := matrixAct (P i) φ
  let B (g : Group) := symmetricWeyl ζ (rep (logicalLabel (v g))).val
  let w (i : Trit) : PiLp 2 (fun _ : G => ℂ) := WithLp.toLp 2 fun g => expectation (χ i) (B g.val)
  have hnw (i : Trit) : ‖w i‖ = q i := by
    change ‖w i‖ = ‖χ i‖^2
    apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ g : G, ‖expectation (χ i) (B g.val)‖^2) = (‖χ i‖^2)^2
    by_cases hχ : χ i = 0
    · simp only [hχ, expectation_inner, inner_zero_left, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero]
    have hr : 0 < ‖χ i‖ := norm_pos_iff.mpr hχ
    let f := ((‖χ i‖⁻¹ : ℝ) : ℂ) • χ i
    have hf : ‖f‖ = 1 := by
      dsimp [f]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    have hff : (‖χ i‖ : ℂ) • f = χ i := by
      dsimp [f]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hχsec : χ i ∈ weylSector ζ L c :=
      matrixAct_ternaryProjector_mem_sector hζ.pow_eq_one hsec (rep (logicalLabel u)).property i
    have hfsec : f ∈ weylSector ζ L c := (weylSector ζ L c).smul_mem _ hχsec
    have hf_norm : (∑ x : Config 11 3, ‖f x‖^2) = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), hf, one_pow]
    have hf_eig (a : Trit) : ∃ z : ℂ,
        weylMatrix ζ (rep (a • logicalLabel u)).val *ᵥ (f : Config 11 3 → ℂ) =
          z • (f : Config 11 3 → ℂ) := by
      apply weyl_eigen_of_symmetricWeyl_eigen hζ.pow_eq_one _ _ (c := ternaryCharacter ζ i ^ a.val)
      dsimp only [f]
      rw [matrixAct_smul, map_smul, Submodule.coe_smul,
        matrixAct_ternaryProjector_eigenline hζ.pow_eq_one, smul_comm]
    have hpur := conditioned_weight_sum hζ hd rep E hE hcomm f hf_norm
      (fun b => ⟨c b, weylSector_eigenvector hfsec b⟩) u v
      (fun g _ => ⟨(hv g).1, hchoose g⟩) hf_eig
    have hpur' : ∑ g : G, physicalWeight ζ rep f (v g.val) = 1 := by
      rw [← sum_subtype S (fun _ => Iff.rfl) (fun g => physicalWeight ζ rep f (v g))]
      exact hpur
    have hval (g : G) : ‖expectation (χ i) (B g.val)‖^2 =
        (‖χ i‖^2)^2 * physicalWeight ζ rep f (v g.val) := by
      have hv := expectation_real_smul ‖χ i‖ f (B g.val)
      rw [hff] at hv
      rw [hv, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
      rw [symmetricWeyl_expectation_norm hζ.pow_eq_one]
      rfl
    simp_rw [hval, ← mul_sum, hpur', mul_one]
  have hwSum : ‖∑ i : Trit, w i‖ ≤ 2*ε := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    have hcoord (g : G) : (∑ i : Trit, w i) g = expectation φ (B g.val) := by
      have hd' := (mem_filter.mp g.property).2
      have hc : Commute U (B g.val) := by
        apply symmetricWeyl_commute hζ.pow_eq_one
        rw [hcomm]
        exact (commute_of_code (v g.val) u).mp (group_directions_commute _ _ _ (hv g.val).1 hd')
      have h := expectation_ternaryProjector_decompose hζ U (B g.val) hU3 hUU hc φ 0
      simp only [pow_zero, one_mul] at h
      change (WithLp.ofLp (∑ i : Trit, w i)) g = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact h.symm
    simp only [hcoord]
    have hle : (∑ g : G, ‖expectation φ (B g.val)‖^2) ≤ ∑ _g : G, ε^2 :=
      sum_le_sum fun g _ => by
        rw [symmetricWeyl_expectation_norm hζ.pow_eq_one]
        exact (hv g.val).2
    have hG : Fintype.card G = 4 := (Fintype.card_coe S).trans (incidence_degree u)
    rw [sum_const, card_univ, hG, nsmul_eq_mul] at hle
    norm_num at hle
    nlinarith
  have hnorms : ∑ i : Trit, ‖w i‖ = 1 := by simp_rw [hnw, hs]
  have h := LogicalLine.conditional_mass_le_of_sum_norm w ε hnorms hwSum j
  rwa [hnw] at h

end AME113Results.RankNine
