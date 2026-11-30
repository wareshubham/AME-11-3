import AME113Results.QutritWeylAlgebra

/-! Projection onto an actual joint qutrit Weyl line from two approximate
projective commutators. All operators and coefficients are concrete. -/
namespace AME113Results.QutritWeylProjection

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands QutritMonomial QutritWeylAlgebra Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

def phase (g v : Trit × Trit) : Trit := g.2*v.1-g.1*v.2

theorem conjugate_star {ζ : ℂ} (hζ : ζ^3 = 1) (g v : Trit × Trit) :
    (weyl ζ g)ᴴ*(weyl ζ v)ᴴ*weyl ζ g =
      (ternaryCharacter ζ (phase g v)) • (weyl ζ v)ᴴ := by
  simp only [local_star hζ,Matrix.smul_mul,Matrix.mul_smul,local_mul hζ,
    smul_smul,← ternaryCharacter_add hζ]
  have he : -g + -v + g = -v := by abel
  rw [he]
  congr 2
  simp only [phase,Prod.fst_neg,Prod.snd_neg,Prod.snd_add]
  ring

theorem coeff_conjugate {ζ : ℂ} (hζ : ζ^3 = 1)
    (g v : Trit × Trit) (W : QutritMatrix) :
    coeff ζ v (weyl ζ g*W*(weyl ζ g)ᴴ) =
      ternaryCharacter ζ (phase g v)*coeff ζ v W := by
  have he : Matrix.trace ((weyl ζ v)ᴴ*(weyl ζ g*W*(weyl ζ g)ᴴ)) =
      Matrix.trace (((weyl ζ g)ᴴ*(weyl ζ v)ᴴ*weyl ζ g)*W) := by
    calc
      _ = Matrix.trace (((weyl ζ v)ᴴ*weyl ζ g*W)*(weyl ζ g)ᴴ) := by
        congr 1; noncomm_ring
      _ = Matrix.trace ((weyl ζ g)ᴴ*((weyl ζ v)ᴴ*weyl ζ g*W)) := Matrix.trace_mul_comm _ _
      _ = _ := by congr 1; noncomm_ring
  rw [coeff,he,conjugate_star hζ,Matrix.smul_mul,Matrix.trace_smul]
  change (1/3 : ℂ)*(ternaryCharacter ζ (phase g v)*_) = _
  rw [coeff]
  ring

def defect (ζ : ℂ) (g : Trit × Trit) (t : Trit) (W : QutritMatrix) : QutritMatrix :=
  weyl ζ g*W*(weyl ζ g)ᴴ-(ternaryCharacter ζ t) • W

theorem coeff_defect {ζ : ℂ} (hζ : ζ^3 = 1)
    (g v : Trit × Trit) (t : Trit) (W : QutritMatrix) :
    coeff ζ v (defect ζ g t W) =
      (ternaryCharacter ζ (phase g v)-ternaryCharacter ζ t)*coeff ζ v W := by
  rw [defect,coeff_sub,coeff_conjugate hζ,coeff_smul]
  ring

theorem defect_norm {ζ : ℂ} (hζ : ζ^3 = 1)
    (g : Trit × Trit) (t : Trit) (W : QutritMatrix) :
    ‖defect ζ g t W‖ = ‖weyl ζ g*W-(ternaryCharacter ζ t) • (W*weyl ζ g)‖ := by
  let U := weylUnitary hζ g
  have hU : weyl ζ g*(weyl ζ g)ᴴ = 1 := Unitary.coe_mul_star_self U
  have he : defect ζ g t W =
      (weyl ζ g*W-(ternaryCharacter ζ t) • (W*weyl ζ g))*(weyl ζ g)ᴴ := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc W,hU,mul_one]
    rfl
  rw [he]
  change ‖(weyl ζ g*W-(ternaryCharacter ζ t) • (W*weyl ζ g))*
    ((star U : Matrix.unitaryGroup (Fin 3) ℂ) : QutritMatrix)‖ = _
  rw [CStarRing.norm_mul_coe_unitary]

theorem defect_frob {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (g : Trit × Trit) (t : Trit) (W : QutritMatrix) :
    frobSq (defect ζ g t W) =
      9*∑ v : Trit × Trit, if phase g v = t then 0 else ‖coeff ζ v W‖^2 := by
  rw [coeff_parseval hζ]
  have he (v : Trit × Trit) : ‖coeff ζ v (defect ζ g t W)‖^2 =
      3*(if phase g v = t then 0 else ‖coeff ζ v W‖^2) := by
    rw [coeff_defect hζ.pow_eq_one]
    by_cases hv : phase g v = t
    · simp [hv]
    · rw [norm_mul,mul_pow,character_separation hζ _ _ hv,if_neg hv]
  simp_rw [he,← mul_sum]
  ring

theorem projection_error_frob {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (w : Trit × Trit) (W : QutritMatrix) :
    frobSq (W-(coeff ζ w W) • weyl ζ w) =
      3*∑ v : Trit × Trit, if v = w then 0 else ‖coeff ζ v W‖^2 := by
  rw [coeff_parseval hζ]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [coeff_sub,coeff_smul,coeff_weyl hζ]
  by_cases hv : v = w <;> simp [hv]

theorem projection_pythagoras {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (w : Trit × Trit) (W : QutritMatrix) :
    frobSq (W-(coeff ζ w W) • weyl ζ w)+3*‖coeff ζ w W‖^2 = frobSq W := by
  rw [projection_error_frob hζ,coeff_parseval hζ W]
  have he : (∑ v : Trit × Trit, if v = w then 0 else ‖coeff ζ v W‖^2)+
      ‖coeff ζ w W‖^2 = ∑ v : Trit × Trit, ‖coeff ζ v W‖^2 := by
    have hc : ‖coeff ζ w W‖^2 =
        ∑ v : Trit × Trit, if v = w then ‖coeff ζ v W‖^2 else 0 := by simp
    rw [hc,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases hv : v = w <;> simp [hv]
  linarith

theorem joint_projection_bound {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (W : QutritMatrix) (q a t : Trit) (hq : q ≠ 0)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hZ : ‖weyl ζ (0,1)*W-(ternaryCharacter ζ a) • (W*weyl ζ (0,1))‖ ≤ μ)
    (hX : ‖weyl ζ (q,0)*W-(ternaryCharacter ζ t) • (W*weyl ζ (q,0))‖ ≤ 9*μ) :
    ∃ w : Trit × Trit, frobSq (W-(coeff ζ w W) • weyl ζ w) ≤ 82*μ^2 := by
  let w : Trit × Trit := (a,-(q⁻¹*t))
  have hw (v : Trit × Trit) (h : phase (0,1) v = a ∧ phase (q,0) v = t) : v = w := by
    apply Prod.ext
    · simpa [phase,w] using h.1
    · have hm : q*v.2 = -t := by
        have he := congrArg Neg.neg h.2
        simpa [phase] using he
      change v.2 = -(q⁻¹*t)
      calc
        v.2 = q⁻¹*(q*v.2) := by rw [← mul_assoc,inv_mul_cancel₀ hq,one_mul]
        _ = _ := by rw [hm]; ring
  have hsum : (∑ v : Trit × Trit, if v = w then 0 else ‖coeff ζ v W‖^2) ≤
      (∑ v : Trit × Trit, if phase (0,1) v = a then 0 else ‖coeff ζ v W‖^2)+
      (∑ v : Trit × Trit, if phase (q,0) v = t then 0 else ‖coeff ζ v W‖^2) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    by_cases hv : v = w
    · simp only [if_pos hv]
      positivity
    · by_cases hza : phase (0,1) v = a
      · have hxt : phase (q,0) v ≠ t := fun h => hv (hw v ⟨hza,h⟩)
        simp [hv,hza,hxt]
      · by_cases hxt : phase (q,0) v = t
        · simp [hv,hza,hxt]
        · simp only [if_neg hv,if_neg hza,if_neg hxt]
          linarith [sq_nonneg ‖coeff ζ v W‖]
  have hZf := frobSq_le_three_opNorm_sq (defect ζ (0,1) a W)
  have hXf := frobSq_le_three_opNorm_sq (defect ζ (q,0) t W)
  rw [defect_norm hζ.pow_eq_one] at hZf hXf
  have hZsq := (sq_le_sq₀ (norm_nonneg _) hμ).mpr hZ
  have hXsq := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 9*μ by positivity)).mpr hX
  refine ⟨w,?_⟩
  rw [projection_error_frob hζ]
  rw [defect_frob hζ] at hZf hXf
  nlinarith

end
end AME113Results.QutritWeylProjection
