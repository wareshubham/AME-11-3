import AME113Results.WeylSectors

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

private theorem rankTen_parseval_bound {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 10)
    {c : L → ℂ} (φ : StateVector 11 3) (hφ : ‖φ‖ = 1) (hm : φ ∈ weylSector ζ L c)
    {b : ℝ} (hb : 0 ≤ b)
    (hsmall : ∀ u ∈ pauliCentralizer L, u ∉ L → ‖expectation φ (weylMatrix ζ u)‖ ≤ b) :
    1/2 ≤ b := by
  classical
  let C := pauliCentralizer L
  let s := (univ : Finset (PauliLabel 11)).filter (· ∈ L)
  let t := (univ : Finset (PauliLabel 11)).filter (· ∈ C)
  let f (u : PauliLabel 11) := ‖expectation φ (weylMatrix ζ u)‖^2
  have hs : s ⊆ t := by
    intro u hu
    simp only [s, t, mem_filter, mem_univ, true_and] at hu ⊢
    exact le_pauliCentralizer hL hu
  have hc : Module.finrank Trit C = 12 := by rw [finrank_pauliCentralizer, hd]
  have card_filter (V : Submodule Trit (PauliLabel 11)) :
      ((univ : Finset (PauliLabel 11)).filter (· ∈ V)).card = 3 ^ Module.finrank Trit V := by
    let inst : Fintype V := Fintype.ofFinite V
    rw [← Fintype.card_subtype (· ∈ V), Module.card_eq_pow_finrank (K := Trit)]
    congr 1
  have hcs : s.card = 59049 := by rw [card_filter L, hd]; decide
  have hct : t.card = 531441 := by rw [card_filter C, hc]; decide
  have hdiff : (t \ s).card = 472392 := by rw [card_sdiff_of_subset hs, hct, hcs]
  have hnormsum : (∑ x : Config 11 3, ‖φ x‖^2) = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), hφ, one_pow]
  have htot : ∑ u, f u = 177147 := by
    have h := weyl_expectation_parseval hζ φ
    rw [hnormsum, one_pow, mul_one] at h
    have hcard : Fintype.card (Config 11 3) = 177147 := by
      simp [Config]
    rw [hcard] at h
    exact h
  have hzero (u : PauliLabel 11) (hu : u ∉ t) : f u = 0 := by
    have hu' : u ∉ C := by simpa [t] using hu
    rw [mem_pauliCentralizer] at hu'
    push Not at hu'
    obtain ⟨w, hw, hcomm⟩ := hu'
    simp only [f, weyl_noncommuting_expectation_zero hζ φ hnormsum u w
      (weylSector_eigenvector hm ⟨w, hw⟩) hcomm, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have h1 : (∑ u ∈ s, f u) ≤ 59049 := by
    calc
      _ ≤ ∑ _u ∈ s, (1 : ℝ) := sum_le_sum fun u _ => by
        have h := weyl_expectation_norm_le hζ.pow_eq_one u φ
        rw [hφ, one_pow] at h
        simpa only [f, one_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by simp [hcs]
  have h2 : (∑ u ∈ t \ s, f u) ≤ 472392*b^2 := by
    calc
      _ ≤ ∑ _u ∈ t \ s, b^2 := sum_le_sum fun u hu => by
        have hp := mem_sdiff.mp hu
        exact pow_le_pow_left₀ (norm_nonneg _) (hsmall u (by simpa [t] using hp.1)
          (by simpa [s] using hp.2)) 2
      _ = _ := by simp [hdiff, nsmul_eq_mul]
  have hsum : (∑ u ∈ t \ s, f u) + ∑ u ∈ s, f u = 177147 := by
    rw [sum_sdiff hs]
    exact (sum_subset (subset_univ t) (fun u _ hu => hzero u hu)).trans htot
  have hsq : (1/2 : ℝ)^2 ≤ b^2 := by linarith
  exact (sq_le_sq₀ (by norm_num) hb).mp hsq

/-- Under Danielsen's classification, any rank-ten common Weyl eigenspace
receives at most two thirds of the probability of an AME(11,3) state. -/
theorem ame_rankTen_sector_mass_le_two_thirds (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 10)
    (c : L → ℂ) : ‖(weylSector ζ L c).starProjection ψ‖^2 ≤ 2/3 := by
  classical
  let P := (weylSector ζ L c).starProjection ψ
  by_cases hp : P = 0
  · change ‖P‖^2 ≤ _
    rw [hp, norm_zero]
    norm_num
  obtain ⟨φ, hm, hφ, hscale⟩ := weylSector_normalized_projection c ψ hp
  have hpn : 0 < ‖P‖^2 := pow_pos (norm_pos_iff.mpr hp) _
  change (‖P‖ : ℂ) • φ = P at hscale
  change ‖P‖^2 ≤ _
  by_cases hlow : ∃ w ∈ L, w ≠ 0 ∧ pauliWeight w ≤ 5
  · obtain ⟨w, hw, hw0, hwt⟩ := hlow
    have hb := ame_low_weight_eigenvector_overlap_le hψ hζ hw0 hwt φ hφ
      (weylSector_eigenvector hm ⟨w, hw⟩)
    rw [weylSector_projection_overlap c ψ φ hφ hm hscale] at hb
    change ‖P‖^2 ≤ _ at hb
    linarith
  push Not at hlow
  have hsplit : ‖P‖^2 + ‖ψ-P‖^2 = 1 := by
    have h := weylSector_projection_norm_split (ζ := ζ) c ψ
    change ‖P‖^2 + ‖ψ-P‖^2 = ‖ψ‖^2 at h
    rw [h, PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), AME113.sum_normSq_eq_one hψ]
  let b := ‖ψ-P‖^2 / ‖P‖^2
  have hb : 0 ≤ b := div_nonneg (sq_nonneg _) hpn.le
  have hbound (u : PauliLabel 11) (hu : u ∈ pauliCentralizer L) (hun : u ∉ L) :
      ‖expectation φ (weylMatrix ζ u)‖ ≤ b := by
    obtain ⟨v, hv, a, ha, hw0, hw5⟩ := low_weight_of_rank_ten_extension hD hL hd hlow hu hun
    let w := v + a • u
    have hwc : w ∈ pauliCentralizer L :=
      (pauliCentralizer L).add_mem (le_pauliCentralizer hL hv) ((pauliCentralizer L).smul_mem a hu)
    have he := expectation_starProjection_add hζ.pow_eq_one c ψ hwc
    change expectation ψ (weylMatrix ζ w) = expectation P (weylMatrix ζ w) +
      expectation (ψ-P) (weylMatrix ζ w) at he
    rw [ame_weyl_expectation_zero hψ hζ hw0 hw5, eq_comm, add_eq_zero_iff_eq_neg] at he
    have hn : ‖expectation P (weylMatrix ζ w)‖ ≤ ‖ψ-P‖^2 := by
      rw [he, norm_neg]
      exact weyl_expectation_norm_le hζ.pow_eq_one w _
    have hrescale := expectation_real_smul ‖P‖ φ (weylMatrix ζ w)
    rw [hscale] at hrescale
    rw [hrescale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hn
    have hnormsum : (∑ x : Config 11 3, ‖φ x‖^2) = 1 := by
      rw [← PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), hφ, one_pow]
    have hw : ‖expectation φ (weylMatrix ζ w)‖ = ‖expectation φ (weylMatrix ζ (a • u))‖ := by
      have h := weyl_expectation_norm_add_eigenlabel hζ.pow_eq_one φ hnormsum (a • u) v
        (weylSector_eigenvector hm ⟨v, hv⟩)
      simpa only [w, add_comm] using h
    rw [hw] at hn
    have ha' : a = 1 ∨ a = -1 := (show ∀ a : Trit, a ≠ 0 → a = 1 ∨ a = -1 by decide) a ha
    rcases ha' with rfl | rfl
    · rw [one_smul] at hn
      exact (le_div_iff₀ hpn).mpr (by rwa [mul_comm])
    · rw [neg_smul, one_smul, weyl_expectation_norm_neg hζ.pow_eq_one] at hn
      exact (le_div_iff₀ hpn).mpr (by rwa [mul_comm])
  have hl := rankTen_parseval_bound hζ hL hd φ hφ hm hb hbound
  have hl' := (le_div_iff₀ hpn).mp hl
  linarith

end AME113Results
