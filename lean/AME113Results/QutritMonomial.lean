import AME113Results.QutritClockBands

/-! Unitary normalization of an actual cyclic band of a qutrit matrix. -/
namespace AME113Results.QutritMonomial

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

def shiftIndex (q : Trit) (j : Fin 3) : Fin 3 :=
  (ZMod.finEquiv 3).symm (finTrit j+q)

@[simp] theorem finTrit_shiftIndex (q : Trit) (j : Fin 3) :
    finTrit (shiftIndex q j) = finTrit j+q := by
  fin_cases q <;> fin_cases j <;> decide

theorem shift_condition (q : Trit) (i j : Fin 3) :
    finTrit i = finTrit j+q ↔ i = shiftIndex q j := by
  rw [← finTrit_shiftIndex,finTrit_injective.eq_iff]

def shiftMatrix (q : Trit) : QutritMatrix :=
  fun i j => if finTrit i = finTrit j+q then 1 else 0

theorem shiftMatrix_weyl (ζ : ℂ) (q : Trit) : shiftMatrix q = weyl ζ (q,0) := by
  ext i j
  simp [shiftMatrix,weyl_apply]

theorem shiftMatrix_unitary (q : Trit) : shiftMatrix q ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,shiftMatrix]
  rw [sum_eq_single (shiftIndex q i)]
  · rw [if_pos (finTrit_shiftIndex q i),star_one,one_mul]
    have he : finTrit (shiftIndex q i) = finTrit j+q ↔ i = j := by
      rw [finTrit_shiftIndex,add_left_inj,finTrit_injective.eq_iff]
    simp only [he]
    rfl
  · intro k _ hk
    rw [if_neg ((shift_condition q k i).not.mpr hk),star_zero,zero_mul]
  · simp

def shiftUnitary (q : Trit) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨shiftMatrix q,shiftMatrix_unitary q⟩

def weightedShift (q : Trit) (d : Fin 3 → ℂ) : QutritMatrix :=
  shiftMatrix q*Matrix.diagonal d

theorem weightedShift_norm (q : Trit) (d : Fin 3 → ℂ) : ‖weightedShift q d‖ = ‖d‖ := by
  change ‖(shiftUnitary q : QutritMatrix)*Matrix.diagonal d‖ = _
  rw [CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]

theorem weightedShift_sub (q : Trit) (d e : Fin 3 → ℂ) :
    weightedShift q d-weightedShift q e = weightedShift q (fun j => d j-e j) := by
  rw [weightedShift,weightedShift,← Matrix.mul_sub,Matrix.diagonal_sub]
  rfl

theorem diagonal_unitary (d : Fin 3 → ℂ) (hd : ∀ j, ‖d j‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    have h := Complex.mul_conj' (d i)
    simpa [hd i,mul_comm] using h
  · simp [hij]

theorem weightedShift_unitary (q : Trit) (d : Fin 3 → ℂ) (hd : ∀ j, ‖d j‖ = 1) :
    weightedShift q d ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  mul_mem (shiftMatrix_unitary q) (diagonal_unitary d hd)

theorem weightedShift_basis_norm (q : Trit) (d : Fin 3 → ℂ) (j : Fin 3) :
    ‖act (weightedShift q d) (basisVector j)‖ = ‖d j‖ := by
  change ‖act ((shiftUnitary q : QutritMatrix)*Matrix.diagonal d) (basisVector j)‖ = _
  rw [← act_mul,act_norm_unitary,act_diagonal_basisVector,norm_smul,basisVector_norm,mul_one]

def bandCoefficient (q : Trit) (W : QutritMatrix) (j : Fin 3) : ℂ := W (shiftIndex q j) j

theorem band_eq_weightedShift (q : Trit) (W : QutritMatrix) :
    band q W = weightedShift q (bandCoefficient q W) := by
  ext i j
  simp only [weightedShift,Matrix.mul_diagonal,shiftMatrix,band,shift_condition]
  by_cases hij : i = shiftIndex q j
  · subst i; simp [bandCoefficient]
  · simp [hij]

theorem normalize_scalar {z : ℂ} (hz : z ≠ 0) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ‖z-t‖ = |‖z‖-1| := by
  let t := (‖z‖ : ℂ)⁻¹*z
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have ht : ‖t‖ = 1 := by simp [t,norm_inv,hn]
  have hm : (‖z‖ : ℂ)*t = z := by dsimp only [t]; field_simp
  have he : z-t = ((‖z‖-1 : ℝ) : ℂ)*t := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,hm,one_mul]
  refine ⟨t,ht,?_⟩
  rw [he,norm_mul,ht,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem exists_unitary_shift_near {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W) (q : Trit)
    {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1)
    (hcomm : ‖clock ζ*W-(ternaryCharacter ζ q) • (W*clock ζ)‖ ≤ μ) :
    ∃ d : Fin 3 → ℂ, (∀ j, ‖d j‖ = 1) ∧ ‖W-weightedShift q d‖ ≤ 2*μ := by
  classical
  have hb := (band_error hζ W q hμ hcomm).2
  let U : Matrix.unitaryGroup (Fin 3) ℂ := ⟨W,hasClockSpectrum_unitary hζ.pow_eq_one hW⟩
  have hnorm (j : Fin 3) : ‖act W (basisVector j)‖ = 1 :=
    (act_norm_unitary U _).trans (basisVector_norm j)
  have hc (j : Fin 3) : |‖bandCoefficient q W j‖-1| ≤ μ := by
    have h := abs_norm_sub_norm_le (act (band q W) (basisVector j)) (act W (basisVector j))
    rw [band_eq_weightedShift,weightedShift_basis_norm,hnorm,← act_sub_matrix] at h
    refine h.trans ((act_norm_le _ _).trans ?_)
    simpa only [basisVector_norm,mul_one,norm_sub_rev,← band_eq_weightedShift] using hb
  have hz (j : Fin 3) : bandCoefficient q W j ≠ 0 := by
    intro he
    have h := hc j
    simp [he] at h
    linarith
  choose d hd hdiff using fun j => normalize_scalar (hz j)
  refine ⟨d,hd,?_⟩
  have he : ‖band q W-weightedShift q d‖ ≤ μ := by
    rw [band_eq_weightedShift,weightedShift_sub,weightedShift_norm]
    apply (pi_norm_le_iff_of_nonneg hμ).mpr
    intro j
    rw [hdiff j]
    exact hc j
  have ht := dist_triangle W (band q W) (weightedShift q d)
  simp only [dist_eq_norm] at ht
  exact ht.trans (by linarith)

end
end AME113Results.QutritMonomial
