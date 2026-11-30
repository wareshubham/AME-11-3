import AME113Results.QutritWeylProjection
import AME113Results.QutritUnitarySpectral
import AME113Results.QutritShiftGauge

/-! Norm and spectral repair of an actual projected Weyl coefficient. -/
namespace AME113Results.QutritScalarRounding

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands QutritMonomial QutritWeylAlgebra
  QutritWeylProjection QutritShiftGauge Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

theorem exists_weyl_eigenvector {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (v : Trit × Trit) :
    ∃ (u : QutritVector) (r : Fin 3), ‖u‖ = 1 ∧ act (weyl ζ v) u = (ζ^r.val) • u := by
  obtain ⟨b,d,he,_⟩ := QutritUnitarySpectral.exists_eigenbasis (weylUnitary hζ.pow_eq_one v)
  let u : QutritVector := b 0
  have hu : ‖u‖ = 1 := b.norm_eq_one 0
  have hd : act (weyl ζ v) u = (d 0) • u := he 0
  have hc : act ((weyl ζ v)^3) u = (d 0)^3 • u := by
    rw [pow_succ,pow_two,← act_mul,hd,act_smul,← act_mul,hd,act_smul,hd]
    simp only [smul_smul]
    congr 1
    ring
  have hz : ((d 0)^3-1) • u = 0 := by
    rw [sub_smul,one_smul,← hc,local_pow_three hζ.pow_eq_one,act_one,sub_self]
  have hn := congrArg norm hz
  rw [norm_smul,hu,mul_one,norm_zero] at hn
  have hroot : (d 0)^3 = 1 := sub_eq_zero.mp (norm_eq_zero.mp hn)
  obtain ⟨r,hr,heq⟩ := hζ.eq_pow_of_pow_eq_one hroot
  exact ⟨u,⟨r,hr⟩,hu,heq ▸ hd⟩

theorem exists_unit_scalar_rounding {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W) (w : Trit × Trit)
    {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1/290)
    (hf : frobSq (W-(coeff ζ w W) • weyl ζ w) ≤ 82*μ^2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖W-z • weyl ζ w‖ ≤ (19/2)*μ := by
  let U : Matrix.unitaryGroup (Fin 3) ℂ := ⟨W,hasClockSpectrum_unitary hζ.pow_eq_one hW⟩
  have hWf : frobSq W = 3 := frobSq_unitary U
  have hp := projection_pythagoras hζ w W
  rw [hWf] at hp
  have hc0 := norm_nonneg (coeff ζ w W)
  have hc1 : ‖coeff ζ w W‖ ≤ 1 := by
    nlinarith [frobSq_nonneg (W-(coeff ζ w W) • weyl ζ w)]
  have hm := (sq_le_sq₀ hμ (by norm_num : (0 : ℝ) ≤ 1/290)).mpr hsmall.le
  have hcn : coeff ζ w W ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hp
    rw [hz] at hf
    nlinarith
  obtain ⟨z,hz,hdiff⟩ := normalize_scalar hcn
  have hmod : ‖coeff ζ w W-z‖ ≤ (82/3)*μ^2 := by
    rw [hdiff,abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1)]
  have hE : ‖W-(coeff ζ w W) • weyl ζ w‖ ≤ (91/10)*μ := by
    apply opNorm_le_of_frobSq_le _ _ (by positivity)
    nlinarith [sq_nonneg μ]
  have hM : ‖weyl ζ w‖ = 1 := CStarRing.norm_coe_unitary (weylUnitary hζ.pow_eq_one w)
  have hrepair : ‖(coeff ζ w W) • weyl ζ w-z • weyl ζ w‖ ≤ (82/3)*μ^2 := by
    rw [← sub_smul,norm_smul,hM,mul_one]
    exact hmod
  have hμ2 : μ^2 ≤ μ/290 := by
    have hh := mul_le_mul_of_nonneg_left hsmall.le hμ
    nlinarith
  have ht := dist_triangle W ((coeff ζ w W) • weyl ζ w) (z • weyl ζ w)
  simp only [dist_eq_norm] at ht
  refine ⟨z,hz,?_⟩
  nlinarith

theorem round_unit_scalar_to_root {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W) (w : Trit × Trit)
    (z : ℂ) {ε : ℝ} (_hε : 0 ≤ ε) (hnear : ‖W-z • weyl ζ w‖ ≤ ε) :
    ∃ c : Trit, ‖W-(ternaryCharacter ζ c) • weyl ζ w‖ ≤ 2*ε := by
  obtain ⟨u,r,hu,hr⟩ := exists_weyl_eigenvector hζ w
  obtain ⟨k,hk⟩ := exists_near_cube_root hW u hu (z*ζ^r.val)
  have he : (z*ζ^r.val) • u = act (z • weyl ζ w) u := by
    rw [act_smul_matrix,hr,smul_smul]
  rw [he,← act_sub_matrix] at hk
  have hdist : ‖ζ^k.val-z*ζ^r.val‖ ≤ ε :=
    hk.trans ((act_norm_le _ _).trans (by simpa only [hu,mul_one] using hnear))
  let c := finTrit k-finTrit r
  have hc : ternaryCharacter ζ c*ζ^r.val = ζ^k.val := by
    rw [← ternaryCharacter_finTrit ζ r,← ternaryCharacter_add hζ.pow_eq_one]
    simp only [c,sub_add_cancel,ternaryCharacter_finTrit]
  have hphase : ‖z-ternaryCharacter ζ c‖ ≤ ε := by
    have hn : ‖ζ^r.val‖ = 1 := by
      rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by decide),one_pow]
    calc
      ‖z-ternaryCharacter ζ c‖ = ‖(z-ternaryCharacter ζ c)*ζ^r.val‖ := by rw [norm_mul,hn,mul_one]
      _ = ‖z*ζ^r.val-ζ^k.val‖ := by rw [sub_mul,hc]
      _ ≤ ε := by rwa [norm_sub_rev]
  have hM : ‖weyl ζ w‖ = 1 := CStarRing.norm_coe_unitary (weylUnitary hζ.pow_eq_one w)
  have hb : ‖z • weyl ζ w-(ternaryCharacter ζ c) • weyl ζ w‖ ≤ ε := by
    rw [← sub_smul,norm_smul,hM,mul_one]
    exact hphase
  have ht := dist_triangle W (z • weyl ζ w) ((ternaryCharacter ζ c) • weyl ζ w)
  simp only [dist_eq_norm] at ht
  exact ⟨c,ht.trans (by linarith)⟩

theorem rounded_weyl_nonzero {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W) (w : Trit × Trit) (c : Trit)
    {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1/290)
    (hnear : ‖W-(ternaryCharacter ζ c) • weyl ζ w‖ ≤ 19*μ) : w ≠ 0 := by
  intro hw
  rw [hw,local_zero] at hnear
  let r : Fin 3 := ⟨c.val,ZMod.val_lt c⟩
  obtain ⟨j,hjr⟩ := exists_ne r
  obtain ⟨u,hu,he⟩ := exists_clock_eigenvector hW j
  have hact : act (W-(ternaryCharacter ζ c) • (1 : QutritMatrix)) u =
      (ζ^j.val-ternaryCharacter ζ c) • u := by
    rw [act_sub_matrix,he,act_smul_matrix,act_one,sub_smul]
  have hb := act_norm_le (W-(ternaryCharacter ζ c) • (1 : QutritMatrix)) u
  rw [hact,norm_smul,hu,mul_one,mul_one] at hb
  have hs := cube_root_separation hζ j r hjr
  change ‖ζ^j.val-ternaryCharacter ζ c‖^2 = 3 at hs
  have hsq := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 19*μ by positivity)).mpr (hb.trans hnear)
  have hm := (sq_le_sq₀ hμ (by norm_num : (0 : ℝ) ≤ 1/290)).mpr hsmall.le
  nlinarith

theorem exists_joint_weyl_rounding {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W) (q a t : Trit) (hq : q ≠ 0)
    {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1/290)
    (hZ : ‖weyl ζ (0,1)*W-(ternaryCharacter ζ a) • (W*weyl ζ (0,1))‖ ≤ μ)
    (hX : ‖weyl ζ (q,0)*W-(ternaryCharacter ζ t) • (W*weyl ζ (q,0))‖ ≤ 9*μ) :
    ∃ (w : Trit × Trit) (c : Trit), w ≠ 0 ∧
      ‖W-(ternaryCharacter ζ c) • weyl ζ w‖ ≤ 19*μ := by
  obtain ⟨w,hf⟩ := joint_projection_bound hζ W q a t hq hμ hZ hX
  obtain ⟨z,_,hz⟩ := exists_unit_scalar_rounding hζ hW w hμ hsmall hf
  obtain ⟨c,hc⟩ := round_unit_scalar_to_root hζ hW w z (by positivity) hz
  have hround : ‖W-(ternaryCharacter ζ c) • weyl ζ w‖ ≤ 19*μ := by nlinarith
  exact ⟨w,c,rounded_weyl_nonzero hζ hW w c hμ hsmall hround,hround⟩

end
end AME113Results.QutritScalarRounding
