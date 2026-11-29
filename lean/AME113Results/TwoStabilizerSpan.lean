import AME113Results.OrthogonalEffects
import AME113Results.RankTen
import AME113Results.StabilizerOverlaps

namespace AME113Results

open OpenQuantumProblem35
open scoped Matrix InnerProductSpace

private theorem real_combo_cross_comm {n : ℕ} (A B : StateVector n 3) (a b : ℂ) :
    (star b * a * ⟪B,A⟫_ℂ).re = (star a * b * ⟪A,B⟫_ℂ).re := by
  have he : ⟪B,A⟫_ℂ = star ⟪A,B⟫_ℂ := (inner_conj_symm B A).symm
  rw [he]
  have h : star b * a * star ⟪A,B⟫_ℂ = star (star a * b * ⟪A,B⟫_ℂ) := by
    rw [star_mul, star_mul, star_star]
    ring
  rw [h, Complex.star_def, Complex.conj_re]

private theorem norm_combo_sq {n : ℕ} (A B : StateVector n 3) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (a b : ℂ) : ‖a • A + b • B‖^2 = ‖a‖^2 + ‖b‖^2 + 2*(star a*b*⟪A,B⟫_ℂ).re := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, hA, hB, mul_one, mul_one,
    inner_smul_left, inner_smul_right, ← mul_assoc]
  change ‖a‖^2 + 2*(star a*b*⟪A,B⟫_ℂ).re + ‖b‖^2 = _
  ring

private theorem expectation_combo_of_fixed {n : ℕ} (U : Matrix (Config n 3) (Config n 3) ℂ)
    (hUnit : Uᴴ*U = 1) (A B : StateVector n 3) (hA : ‖A‖ = 1)
    (hf : matrixAct U A = A) (hz : expectation B U = 0) (a b : ℂ) :
    (expectation (a • A + b • B) U).re = ‖a‖^2 + 2*(star a*b*⟪A,B⟫_ℂ).re := by
  have hAA : ⟪A,A⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hA]; norm_num
  have hadj : matrixAct Uᴴ A = A := by
    rw [← hf, matrixAct_mul, hUnit, matrixAct_one, hf]
  have hcross : ⟪A, matrixAct U B⟫_ℂ = ⟪A,B⟫_ℂ := by
    rw [← Matrix.conjTranspose_conjTranspose U, ← matrixAct_inner_adjoint, hadj]
  have hBB : ⟪B,matrixAct U B⟫_ℂ = 0 := (expectation_inner B U).symm.trans hz
  rw [expectation_inner, matrixAct_add, matrixAct_smul, matrixAct_smul, hf,
    inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, hAA, hBB, hcross, mul_one, mul_zero, add_zero]
  change (a*star a + b*(star a*⟪A,B⟫_ℂ) + a*(star b*⟪B,A⟫_ℂ)).re = _
  rw [show b*(star a*⟪A,B⟫_ℂ) = star a*b*⟪A,B⟫_ℂ by ring,
    show a*(star b*⟪B,A⟫_ℂ) = star b*a*⟪B,A⟫_ℂ by ring, Complex.add_re, Complex.add_re,
    real_combo_cross_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  ring

private theorem real_combo_cross_lower {n : ℕ} (A B : StateVector n 3) (a b : ℂ)
    (hT : ‖a‖^2 + ‖b‖^2 + 2*(star a*b*⟪A,B⟫_ℂ).re = 1)
    (hs : ‖⟪A,B⟫_ℂ‖ ≤ 1/3) : -(1/2 : ℝ) ≤ 2*(star a*b*⟪A,B⟫_ℂ).re := by
  let w := star a*b*⟪A,B⟫_ℂ
  have hn := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
  rw [show ‖w‖ = ‖a‖*‖b‖*‖⟪A,B⟫_ℂ‖ by simp only [w, norm_mul, norm_star]] at hn
  have hu : ‖a‖*‖b‖*‖⟪A,B⟫_ℂ‖ ≤ (‖a‖*‖b‖)*(1/3) :=
    mul_le_mul_of_nonneg_left hs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have ht := sq_nonneg (‖a‖-‖b‖)
  change -w.re ≤ _ at hn
  change ‖a‖^2 + ‖b‖^2 + 2*w.re = 1 at hT
  change -(1/2 : ℝ) ≤ 2*w.re
  nlinarith

private theorem normalized_span_projection {n : ℕ} (S : Submodule ℂ (StateVector n 3))
    (ψ : StateVector n 3) (hP : S.starProjection ψ ≠ 0) :
    let P := S.starProjection ψ
    ∃ φ ∈ S, ‖φ‖ = 1 ∧ (‖P‖ : ℂ) • φ = P ∧ (⟪φ,ψ⟫_ℂ).re = ‖P‖ := by
  dsimp only
  let P := S.starProjection ψ
  let r := ‖P‖
  have hr : 0 < r := norm_pos_iff.mpr hP
  let φ := ((r⁻¹ : ℝ) : ℂ) • P
  have hm : φ ∈ S := S.smul_mem _ (S.starProjection_apply_mem ψ)
  have hφ : ‖φ‖ = 1 := by
    change ‖((r⁻¹ : ℝ) : ℂ) • P‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact inv_mul_cancel₀ hr.ne'
  have hscale : (r : ℂ) • φ = P := by
    change (r : ℂ) • ((r⁻¹ : ℝ) : ℂ) • P = P
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  refine ⟨φ, hm, hφ, hscale, ?_⟩
  have hz := inner_eq_zero_symm.mp (S.starProjection_inner_eq_zero ψ φ hm)
  rw [inner_sub_right, sub_eq_zero] at hz
  rw [hz]
  change (⟪φ,P⟫_ℂ).re = r
  rw [← hscale, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
  simp

private theorem subspace_of_rank {n : ℕ} (L : Submodule Trit (PauliLabel n)) {k : ℕ}
    (hk : k ≤ Module.finrank Trit L) :
    ∃ J : Submodule Trit (PauliLabel n), J ≤ L ∧ Module.finrank Trit J = k := by
  let B := Module.finBasis Trit L
  let e : Fin k ↪ Fin (Module.finrank Trit L) := Fin.castLEEmb hk
  let v (i : Fin k) : PauliLabel n := (B (e i)).val
  have hi : LinearIndependent Trit v :=
    (B.linearIndependent.comp _ e.injective).map' L.subtype L.ker_subtype
  refine ⟨Submodule.span Trit (Set.range v), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (B (e i)).property
  · rw [finrank_span_eq_card hi, Fintype.card_fin]

private theorem norm_projection_mono {n : ℕ} {S T : Submodule ℂ (StateVector n 3)}
    (h : S ≤ T) (ψ : StateVector n 3) : ‖S.starProjection ψ‖ ≤ ‖T.starProjection ψ‖ := by
  have he := S.starProjection_comp_starProjection_of_le h
  have hv := DFunLike.congr_fun he ψ
  change S.starProjection (T.starProjection ψ) = S.starProjection ψ at hv
  rw [← hv]
  exact S.norm_starProjection_apply_le _

private theorem phased_weyl_data {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) {A : StateVector n 3} (hA : ‖A‖ = 1) {z : ℂ}
    (he : weylMatrix ζ u *ᵥ (A : Config n 3 → ℂ) = z • (A : Config n 3 → ℂ)) :
    let U := z⁻¹ • weylMatrix ζ u
    U^3 = 1 ∧ Uᴴ*U = 1 ∧ matrixAct U A = A := by
  dsimp only
  let U := z⁻¹ • weylMatrix ζ u
  have hz := weyl_eigenvalue_cube_one hζ u A hA he
  have hzn : z ≠ 0 := by intro h; simp [h] at hz
  have hi : (z⁻¹)^3 = 1 := by rw [inv_pow, hz, inv_one]
  have hn := Complex.norm_eq_one_of_pow_eq_one hi (by decide)
  have hunit : star (z⁻¹) * z⁻¹ = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hn]
    norm_num
  refine ⟨?_,?_,?_⟩
  · rw [smul_pow, hi, weyl_pow_three hζ, one_smul]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hunit,
      weyl_conjTranspose_mul_self hζ, one_smul]
  · apply PiLp.ext
    intro i
    change ((z⁻¹ • weylMatrix ζ u) *ᵥ (A : Config n 3 → ℂ)) i = A i
    rw [Matrix.smul_mulVec, he, smul_smul, inv_mul_cancel₀ hzn, one_smul]

private theorem cyclicAverage_expectation_re {n : ℕ} (U : Matrix (Config n 3) (Config n 3) ℂ)
    (hU : U^3 = 1) (hUU : Uᴴ*U = 1) (φ : StateVector n 3) (hφ : ‖φ‖ = 1) :
    (expectation φ (cyclicAverage U)).re = (1 + 2*(expectation φ U).re)/3 := by
  have hUa : Uᴴ = U^2 := by
    calc
      Uᴴ = Uᴴ*(U*U^2) := by rw [← pow_succ', hU, mul_one]
      _ = U^2 := by rw [← Matrix.mul_assoc, hUU, one_mul]
  have hI : expectation φ 1 = 1 := by
    rw [expectation_inner, matrixAct_one, inner_self_eq_norm_sq_to_K, hφ]
    norm_num
  have ha := expectation_adjoint φ U
  rw [hUa] at ha
  rw [cyclicAverage, expectation_smul, expectation_add, expectation_add, hI, ha]
  simp [Complex.mul_re, Complex.add_re]
  ring

private theorem low_expectation_forces_projection_gap {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (φ : StateVector 11 3) (hφ : ‖φ‖ = 1)
    {u : PauliLabel 11} (hu : u ≠ 0) (hw : pauliWeight u ≤ 5) (a : ℂ)
    (h3 : (a • weylMatrix ζ u)^3 = 1)
    (hunit : (a • weylMatrix ζ u)ᴴ * (a • weylMatrix ζ u) = 1)
    (hlarge : 1/4 ≤ (expectation φ (a • weylMatrix ζ u)).re) :
    (⟪φ,ψ⟫_ℂ).re^2 ≤ 35/36 := by
  let U := a • weylMatrix ζ u
  let P := cyclicAverage U
  have hψn : ‖ψ‖ = 1 := by
    have hn : ‖ψ‖^2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Config 11 3 => ℂ), AME113.sum_normSq_eq_one hψ]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hn)
  have hp := projector_probability_diff_sq_le P (cyclicAverage_selfAdjoint U h3 hunit)
    (cyclicAverage_idempotent U h3) φ ψ hφ hψn
  have hpφ : 1/2 ≤ (expectation φ P).re := by
    rw [cyclicAverage_expectation_re U h3 hunit φ hφ]
    simpa only [U] using (show (1/2 : ℝ) ≤ (1+2*(expectation φ U).re)/3 by linarith)
  have hpψ : (expectation ψ P).re = 1/3 := by
    change (expectation ψ (cyclicAverage (a • weylMatrix ζ u))).re = _
    rw [ame_cyclicAverage_expectation hψ hζ hu hw a]
    norm_num
  rw [hpψ] at hp
  have hdiff : (1/6 : ℝ) ≤ (expectation φ P).re - 1/3 := by linarith
  have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1/6 by norm_num) hdiff 2
  linarith

private theorem common_low_weight_span_overlap {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (φ A B : StateVector 11 3) (hφ : ‖φ‖ = 1)
    (hA : ‖A‖ = 1) (hAB : ⟪A,B⟫_ℂ ≠ 0) {a b : ℂ} (heq : φ = a • A + b • B)
    {u : PauliLabel 11} (hu : u ≠ 0) (hw : pauliWeight u ≤ 5) {v w : ℂ}
    (hv : matrixAct (weylMatrix ζ u) A = v • A)
    (hw' : matrixAct (weylMatrix ζ u) B = w • B) : ‖⟪φ,ψ⟫_ℂ‖^2 ≤ 1/3 := by
  have h := weyl_eigenvalues_eq_of_nonorthogonal hζ.pow_eq_one u A B hA hv hw' hAB
  have hl : matrixAct (weylMatrix ζ u) φ = v • φ := by
    simp only [heq, matrixAct_add, matrixAct_smul, hv, ← h, hw', smul_add, smul_comm a v, smul_comm b v]
  exact ame_low_weight_eigenvector_overlap_le hψ hζ hu hw φ hφ
    (congrArg (fun f : StateVector 11 3 => (f : Config 11 3 → ℂ)) hl)

private theorem inner_eq_starProjection {n : ℕ} {S : Submodule ℂ (StateVector n 3)}
    (ψ A : StateVector n 3) (hA : A ∈ S) : ⟪A,ψ⟫_ℂ = ⟪A,S.starProjection ψ⟫_ℂ := by
  have h := inner_eq_zero_symm.mp (S.starProjection_inner_eq_zero ψ A hA)
  rwa [inner_sub_right, sub_eq_zero] at h

/-- The span of any two pure eleven-qutrit stabilizer states receives at
most `35 / 36` of an AME state's mass, assuming Danielsen's classification. -/
theorem ame_two_stabilizer_span_mass_le (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L K : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hK : IsIsotropic K)
    (hLd : Module.finrank Trit L = 11) (hKd : Module.finrank Trit K = 11)
    {c : L → ℂ} {d : K → ℂ} (A B : StateVector 11 3) (hA : ‖A‖ = 1) (hB : ‖B‖ = 1)
    (hAS : A ∈ weylSector ζ L c) (hBS : B ∈ weylSector ζ K d) :
    let S := (ℂ ∙ A) ⊔ (ℂ ∙ B)
    ‖S.starProjection ψ‖^2 ≤ 35/36 := by
  classical
  dsimp only
  let S := (ℂ ∙ A) ⊔ (ℂ ∙ B)
  let P := S.starProjection ψ
  change ‖P‖^2 ≤ _
  by_cases hP : P = 0
  · simp [hP]
    norm_num
  obtain ⟨φ, hφS, hφ, hscale, hreal⟩ := normalized_span_projection S ψ hP
  obtain ⟨A', hA', B', hB', heq'⟩ := Submodule.mem_sup.mp hφS
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hA'
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hB'
  have heq := heq'.symm
  have hT := norm_combo_sq A B hA hB a b
  rw [← heq, hφ, one_pow] at hT
  have hAs : A ∈ S := (show ℂ ∙ A ≤ S from le_sup_left) (Submodule.mem_span_singleton_self A)
  have hBs : B ∈ S := (show ℂ ∙ B ≤ S from le_sup_right) (Submodule.mem_span_singleton_self B)
  by_cases hAB : ⟪A,B⟫_ℂ = 0
  · have hBA := inner_eq_zero_symm.mp hAB
    have h₁ := ame_stabilizer_overlap_le_third hD hψ hζ L hLd hL A hA
      (fun u hu => ⟨c ⟨u,hu⟩, weylSector_eigenvector hAS ⟨u,hu⟩⟩)
    have h₂ := ame_stabilizer_overlap_le_third hD hψ hζ K hKd hK B hB
      (fun u hu => ⟨d ⟨u,hu⟩, weylSector_eigenvector hBS ⟨u,hu⟩⟩)
    have hself (x : StateVector 11 3) (hx : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
    have ha : ⟪A,ψ⟫_ℂ = (‖P‖ : ℂ) * a := by
      rw [inner_eq_starProjection ψ A hAs, ← hscale, heq, inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right, hself A hA, hAB, mul_one, mul_zero, add_zero]
    have hb : ⟪B,ψ⟫_ℂ = (‖P‖ : ℂ) * b := by
      rw [inner_eq_starProjection ψ B hBs, ← hscale, heq, inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right, hself B hB, hBA, mul_one, mul_zero, zero_add]
    rw [ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow] at h₁
    rw [hb, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow] at h₂
    simp only [hAB, mul_zero, Complex.zero_re, add_zero] at hT
    nlinarith [congrArg (fun x : ℝ => ‖P‖^2 * x) hT]
  by_cases hs : ‖⟪A,B⟫_ℂ‖ ≤ 1/3
  · have hrt : -(1/2 : ℝ) ≤ 2*(star a*b*⟪A,B⟫_ℂ).re := real_combo_cross_lower A B a b hT.symm hs
    obtain ⟨u, hu, hu0, hwt⟩ := hD L hLd hL
    obtain ⟨v, hv, hv0, hvt⟩ := hD K hKd hK
    have hbound (h : ‖⟪φ,ψ⟫_ℂ‖^2 ≤ 1/3) : ‖P‖^2 ≤ 35/36 := by
      have hp : ‖P‖ ≤ ‖⟪φ,ψ⟫_ℂ‖ := by rw [← hreal]; exact Complex.re_le_norm _
      linarith [pow_le_pow_left₀ (norm_nonneg P) hp 2]
    by_cases huK : u ∈ K
    · exact hbound (common_low_weight_span_overlap hζ hψ φ A B hφ hA hAB heq hu0 hwt
        (mem_weylSector.mp hAS ⟨u,hu⟩) (mem_weylSector.mp hBS ⟨u,huK⟩))
    by_cases hvL : v ∈ L
    · exact hbound (common_low_weight_span_overlap hζ hψ φ A B hφ hA hAB heq hv0 hvt
        (mem_weylSector.mp hAS ⟨v,hvL⟩) (mem_weylSector.mp hBS ⟨v,hv⟩))
    let U := (c ⟨u,hu⟩)⁻¹ • weylMatrix ζ u
    let V := (d ⟨v,hv⟩)⁻¹ • weylMatrix ζ v
    obtain ⟨hU3, hUU, hUA⟩ := phased_weyl_data hζ.pow_eq_one u hA (weylSector_eigenvector hAS ⟨u,hu⟩)
    obtain ⟨hV3, hVV, hVB⟩ := phased_weyl_data hζ.pow_eq_one v hB (weylSector_eigenvector hBS ⟨v,hv⟩)
    have hUB : expectation B U = 0 := by
      rw [expectation_smul, weyl_expectation_zero_outside_maximal hζ hK hKd B hB hBS huK, mul_zero]
    have hVA : expectation A V = 0 := by
      rw [expectation_smul, weyl_expectation_zero_outside_maximal hζ hL hLd A hA hAS hvL, mul_zero]
    have hUφ : (expectation φ U).re = ‖a‖^2 + 2*(star a*b*⟪A,B⟫_ℂ).re := by
      rw [heq]
      exact expectation_combo_of_fixed U hUU A B hA hUA hUB a b
    have hVφ : (expectation φ V).re = ‖b‖^2 + 2*(star a*b*⟪A,B⟫_ℂ).re := by
      rw [heq, add_comm (a • A) (b • B), expectation_combo_of_fixed V hVV B A hB hVB hVA,
        real_combo_cross_comm]
    by_cases hUlarge : 1/4 ≤ (expectation φ U).re
    · rw [← hreal]
      exact low_expectation_forces_projection_gap hζ hψ φ hφ hu0 hwt _ hU3 hUU hUlarge
    · have hVlarge : 1/4 ≤ (expectation φ V).re := by linarith
      rw [← hreal]
      exact low_expectation_forces_projection_gap hζ hψ φ hφ hv0 hvt _ hV3 hVV hVlarge
  · have hov := stabilizer_overlap_cardinality hζ hL hK hLd hKd A B hA hB hAS hBS hAB
    have h10 : 10 ≤ Module.finrank Trit (L ⊓ K : Submodule Trit (PauliLabel 11)) := by
      by_contra ht
      have hp : (3 : ℝ)^Module.finrank Trit (L ⊓ K : Submodule Trit (PauliLabel 11)) ≤ (3 : ℝ)^9 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsq : (1/3 : ℝ)^2 < ‖⟪A,B⟫_ℂ‖^2 :=
        (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mpr (lt_of_not_ge hs)
      norm_num at hov hp hsq
      linarith
    obtain ⟨J, hJ, hJd⟩ := subspace_of_rank (L ⊓ K) h10
    have hJL : J ≤ L := fun u hu => (hJ hu).1
    have hJK : J ≤ K := fun u hu => (hJ hu).2
    let e (u : J) := c ⟨u.val, hJL u.property⟩
    have hAJ : A ∈ weylSector ζ J e := mem_weylSector.mpr fun u =>
      mem_weylSector.mp hAS ⟨u.val, hJL u.property⟩
    have hBJ : B ∈ weylSector ζ J e := by
      apply mem_weylSector.mpr
      intro u
      have ha := mem_weylSector.mp hAS ⟨u.val, hJL u.property⟩
      have hb := mem_weylSector.mp hBS ⟨u.val, hJK u.property⟩
      change _ = c ⟨u.val, hJL u.property⟩ • B
      rw [weyl_eigenvalues_eq_of_nonorthogonal hζ.pow_eq_one u.val A B hA ha hb hAB]
      exact hb
    have hJS : S ≤ weylSector ζ J e := sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hAJ)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hBJ)
    have hJiso : IsIsotropic J := fun u hu v hv => hL u (hJL hu) v (hJL hv)
    have hJbound := ame_rankTen_sector_mass_le_two_thirds hD hψ hζ hJiso hJd e
    have hle := pow_le_pow_left₀ (norm_nonneg P) (norm_projection_mono hJS ψ) 2
    linarith

end AME113Results
