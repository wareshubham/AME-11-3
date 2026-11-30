import AME113Results.QutritConjugation

/-!
# Common-basis rounding of actual qutrit clock-spectrum operators

Every local family satisfying pairwise approximate projective commutation
is rounded in one genuine unitary basis. The resulting nonzero Weyl labels
and exact cube-root phases have operator error at most `19 * μ`.
-/
namespace AME113Results.QutritCommonWeylRounding

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands QutritMonomial QutritWeylAlgebra
  QutritWeylProjection QutritShiftGauge QutritScalarRounding QutritConjugation
  QutritDiagonalRounding Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

theorem exists_common_weyl_rounding {ι : Type*} [Nonempty ι]
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (V : ι → QutritMatrix)
    (hV : ∀ i, HasClockSpectrum ζ (V i))
    {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1/290)
    (hcomm : ∀ i j, ∃ q : Trit, ‖V i*V j-(ternaryCharacter ζ q) • (V j*V i)‖ ≤ μ) :
    ∃ (U : Matrix.unitaryGroup (Fin 3) ℂ) (w : ι → Trit × Trit) (c : ι → Trit),
      ∀ i, w i ≠ 0 ∧
        ‖V i-(ternaryCharacter ζ (c i)) •
          ((U : QutritMatrix)*weyl ζ (w i)*(U : QutritMatrix)ᴴ)‖ ≤ 19*μ := by
  classical
  by_cases hall : ∀ i j, ‖projective ζ 0 (V i) (V j)‖ ≤ μ
  · let a : ι := Classical.choice inferInstance
    obtain ⟨E,hE⟩ := hV a
    change V a = conjugation E (clock ζ) at hE
    let Y (i : ι) := conjugation (star E) (V i)
    have hYa : Y a = clock ζ := by
      dsimp only [Y]
      rw [hE,conjugation_star_cancel]
    have hY (i : ι) : HasClockSpectrum ζ (Y i) := spectrum_conjugation (hV i) (star E)
    have hYcomm (i : ι) : ‖clock ζ*Y i-Y i*clock ζ‖ ≤ μ := by
      have h : ‖projective ζ 0 (Y a) (Y i)‖ ≤ μ := by
        dsimp only [Y]
        rw [projective_conjugation,conjugation_norm]
        exact hall a i
      simpa only [hYa,projective,ternaryCharacter_zero,one_smul] using h
    have hex (i : ι) : ∃ (w : Trit × Trit) (c : Trit), w ≠ 0 ∧
        ‖V i-(ternaryCharacter ζ c) • conjugation E (weyl ζ w)‖ ≤ 19*μ := by
      obtain ⟨c,b,hb,hi⟩ := exists_diagonal_weyl_rounding hζ (hY i) hμ hsmall (hYcomm i)
      have hround := transport_rounding E (V i) (weyl ζ (0,b)) (ternaryCharacter ζ c) hi
      refine ⟨(0,b),c,?_,hround.trans (by linarith)⟩
      exact fun he => hb (congrArg Prod.snd he)
    choose w c hn hr using hex
    exact ⟨E,w,c,fun i => ⟨hn i,hr i⟩⟩
  · push Not at hall
    obtain ⟨a,b,hab⟩ := hall
    obtain ⟨q,hqcomm⟩ := hcomm a b
    have hq : q ≠ 0 := by
      intro he
      subst q
      exact (not_le.mpr hab) hqcomm
    obtain ⟨E,hE⟩ := hV a
    change V a = conjugation E (clock ζ) at hE
    let Y (i : ι) := conjugation (star E) (V i)
    have hYa : Y a = clock ζ := by
      dsimp only [Y]
      rw [hE,conjugation_star_cancel]
    have hY (i : ι) : HasClockSpectrum ζ (Y i) := spectrum_conjugation (hV i) (star E)
    have hYcomm : ‖clock ζ*Y b-(ternaryCharacter ζ q) • (Y b*clock ζ)‖ ≤ μ := by
      have h : ‖projective ζ q (Y a) (Y b)‖ ≤ μ := by
        dsimp only [Y]
        rw [projective_conjugation,conjugation_norm]
        exact hqcomm
      simpa only [hYa,projective] using h
    obtain ⟨D,k,hD,hnear⟩ := exists_root_shift_near hζ (hY b) q hq hμ
      (hsmall.trans (by norm_num)) hYcomm
    change ‖Y b-(ζ^k.val) • conjugation D (shiftMatrix q)‖ ≤ 4*μ at hnear
    let U := E*D
    let Z (i : ι) := conjugation (star D) (Y i)
    have hZU (i : ι) : Z i = conjugation (star U) (V i) := by
      dsimp only [Z,Y,U]
      rw [star_mul,conjugation_comp]
    have hZspec (i : ι) : HasClockSpectrum ζ (Z i) := spectrum_conjugation (hY i) (star D)
    have hZa : Z a = clock ζ := by
      dsimp only [Z]
      rw [hYa,clock_fixed_of_commute ζ D hD]
    have hZb : ‖Z b-(ζ^k.val) • shiftMatrix q‖ ≤ 4*μ := by
      have h : ‖conjugation (star D) (Y b-(ζ^k.val) • conjugation D (shiftMatrix q))‖ ≤ 4*μ := by
        rw [conjugation_norm]
        exact hnear
      rw [map_sub,map_smul,conjugation_star_cancel] at h
      exact h
    have hZn (i j : ι) (r : Trit) :
        ‖projective ζ r (Z i) (Z j)‖ = ‖projective ζ r (V i) (V j)‖ := by
      rw [hZU i,hZU j,projective_conjugation,conjugation_norm]
    have hrootnorm : ‖ζ^k.val‖ = 1 := by
      rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide),one_pow]
    have hex (i : ι) : ∃ (w : Trit × Trit) (c : Trit), w ≠ 0 ∧
        ‖V i-(ternaryCharacter ζ c) • conjugation U (weyl ζ w)‖ ≤ 19*μ := by
      obtain ⟨r,hr⟩ := hcomm a i
      obtain ⟨t,ht⟩ := hcomm b i
      have hZcomm : ‖weyl ζ (0,1)*Z i-(ternaryCharacter ζ r) • (Z i*weyl ζ (0,1))‖ ≤ μ := by
        rw [weyl_clock,← hZa]
        change ‖projective ζ r (Z a) (Z i)‖ ≤ μ
        rw [hZn]
        exact hr
      have hBcomm : ‖projective ζ t (Z b) (Z i)‖ ≤ μ := by rw [hZn]; exact ht
      let Wi : Matrix.unitaryGroup (Fin 3) ℂ :=
        ⟨Z i,hasClockSpectrum_unitary hζ.pow_eq_one (hZspec i)⟩
      have hpert := projective_perturb hζ.pow_eq_one t (Z b) ((ζ^k.val) • shiftMatrix q) Wi
      change ‖projective ζ t ((ζ^k.val) • shiftMatrix q) (Z i)‖ ≤
        ‖projective ζ t (Z b) (Z i)‖+2*‖(ζ^k.val) • shiftMatrix q-Z b‖ at hpert
      rw [projective_smul_left,norm_smul,hrootnorm,one_mul,norm_sub_rev] at hpert
      have hXcomm : ‖weyl ζ (q,0)*Z i-(ternaryCharacter ζ t) • (Z i*weyl ζ (q,0))‖ ≤ 9*μ := by
        rw [← shiftMatrix_weyl ζ q]
        change ‖projective ζ t (shiftMatrix q) (Z i)‖ ≤ 9*μ
        linarith
      obtain ⟨w,c,hw,hround⟩ := exists_joint_weyl_rounding hζ (hZspec i) q r t hq hμ hsmall hZcomm hXcomm
      rw [hZU i] at hround
      exact ⟨w,c,hw,transport_rounding U (V i) (weyl ζ w) (ternaryCharacter ζ c) hround⟩
    choose w c hn hr using hex
    exact ⟨U,w,c,fun i => ⟨hn i,hr i⟩⟩

end
end AME113Results.QutritCommonWeylRounding
