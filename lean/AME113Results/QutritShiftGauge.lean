import AME113Results.QutritMonomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! An actual unitary cyclic shift is a diagonal conjugate of the standard
shift, multiplied by a unit scalar. The scalar is then rounded spectrally. -/
namespace AME113Results.QutritShiftGauge

open QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands QutritMonomial Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

theorem exists_shift_gauge (q : Trit) (hq : q ≠ 0)
    (d : Fin 3 → ℂ) (hd : ∀ j, ‖d j‖ = 1) :
    ∃ (e : Fin 3 → ℂ) (lam : ℂ), (∀ j, ‖e j‖ = 1) ∧ ‖lam‖ = 1 ∧
      weightedShift q d = lam • (Matrix.diagonal e*shiftMatrix q*(Matrix.diagonal e)ᴴ) := by
  classical
  obtain ⟨lam,hlam⟩ := IsAlgClosed.exists_pow_nat_eq (∏ j, d j) (by decide : 0 < 3)
  have hlamn : ‖lam‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg lam) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [← norm_pow,hlam,norm_prod]
    simp [hd]
  have hlamz : lam ≠ 0 := by intro h; simp [h] at hlamn
  have hdz (j : Fin 3) : d j ≠ 0 := by intro h; have hn := hd j; simp [h] at hn
  have hprod : lam^3 = d 0*d 1*d 2 := by
    simpa [Fin.prod_univ_succ,mul_assoc] using hlam
  let e : Fin 3 → ℂ := if q = 1 then ![1,d 0/lam,d 1*d 0/lam^2]
    else ![1,d 2*d 0/lam^2,d 0/lam]
  have he (j : Fin 3) : ‖e j‖ = 1 := by
    dsimp only [e]
    split <;> fin_cases j <;> simp [norm_pow,hd,hlamn]
  have hstar (j : Fin 3) : star (e j) = (e j)⁻¹ := (Complex.inv_eq_conj (he j)).symm
  have hc (j : Fin 3) : d j = lam*e (shiftIndex q j)*star (e j) := by
    rw [hstar]
    have hcases : q = 1 ∨ q = 2 := by
      have h : ∀ r : Trit, r ≠ 0 → r = 1 ∨ r = 2 := by decide +kernel
      exact h q hq
    have hs10 : shiftIndex 1 0 = 1 := by decide
    have hs11 : shiftIndex 1 1 = 2 := by decide
    have hs12 : shiftIndex 1 2 = 0 := by decide
    have hs20 : shiftIndex 2 0 = 2 := by decide
    have hs21 : shiftIndex 2 1 = 0 := by decide
    have hs22 : shiftIndex 2 2 = 1 := by decide
    rcases hcases with rfl | rfl
    all_goals
      have hjcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
      rcases hjcases j with rfl | rfl | rfl
    all_goals
      simp only [e,if_pos rfl,if_neg (by decide : (2 : Trit) ≠ 1),hs10,hs11,hs12,
        hs20,hs21,hs22,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.head_cons,Matrix.tail_cons,inv_one,mul_one]
    all_goals field_simp [hlamz,hdz 0,hdz 1,hdz 2]
    all_goals first | (solve | ring) | linear_combination hprod | linear_combination -hprod
  refine ⟨e,lam,he,hlamn,?_⟩
  ext i j
  simp only [weightedShift,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,shiftMatrix]
  by_cases hij : finTrit i = finTrit j+q
  · have heq := (shift_condition q i j).mp hij
    subst i
    simp only [finTrit_shiftIndex,if_true,one_mul,mul_one]
    simpa only [mul_assoc,Pi.star_apply] using hc j
  · simp [hij]

def uniformVector : QutritVector := WithLp.toLp 2 (fun _ => ((Real.sqrt 3)⁻¹ : ℂ))

theorem uniformVector_norm : ‖uniformVector‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  norm_num [uniformVector,Fin.sum_univ_succ,norm_inv,Real.sqrt_nonneg]

theorem shift_uniformVector (q : Trit) : act (shiftMatrix q) uniformVector = uniformVector := by
  apply PiLp.ext
  intro i
  have hiff (j : Fin 3) : finTrit i = finTrit j+q ↔ j = shiftIndex (-q) i := by
    rw [← finTrit_injective.eq_iff,finTrit_shiftIndex]
    constructor <;> intro h <;> linear_combination -h
  change (∑ j : Fin 3, (if finTrit i = finTrit j+q then (1 : ℂ) else 0) *
    ((Real.sqrt 3)⁻¹ : ℂ)) = ((Real.sqrt 3)⁻¹ : ℂ)
  simp only [hiff,ite_mul,one_mul,zero_mul]
  simp

theorem act_smul_matrix (c : ℂ) (A : QutritMatrix) (u : QutritVector) :
    act (c • A) u = c • act A u := by
  apply PiLp.ext
  intro i
  change ((c • A) *ᵥ (u : Fin 3 → ℂ)) i = _
  rw [Matrix.smul_mulVec]
  rfl

theorem diagonal_commutes_clock (e : Fin 3 → ℂ) (ζ : ℂ) :
    Matrix.diagonal e*clock ζ = clock ζ*Matrix.diagonal e := by
  simp only [clock,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem exists_root_shift_near {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {W : QutritMatrix} (hW : HasClockSpectrum ζ W) (q : Trit) (hq : q ≠ 0)
    {μ : ℝ} (hμ : 0 ≤ μ) (hsmall : μ < 1)
    (hcomm : ‖clock ζ*W-(ternaryCharacter ζ q) • (W*clock ζ)‖ ≤ μ) :
    ∃ (D : Matrix.unitaryGroup (Fin 3) ℂ) (k : Fin 3),
      (D : QutritMatrix)*clock ζ = clock ζ*(D : QutritMatrix) ∧
      ‖W-(ζ^k.val) • ((D : QutritMatrix)*shiftMatrix q*(D : QutritMatrix)ᴴ)‖ ≤ 4*μ := by
  obtain ⟨d,hd,hnear⟩ := exists_unitary_shift_near hζ hW q hμ hsmall hcomm
  obtain ⟨e,lam,he,hlam,hgauge⟩ := exists_shift_gauge q hq d hd
  let D : Matrix.unitaryGroup (Fin 3) ℂ := ⟨Matrix.diagonal e,diagonal_unitary e he⟩
  let u := act (D : QutritMatrix) uniformVector
  have hu : ‖u‖ = 1 := (act_norm_unitary D _).trans uniformVector_norm
  have hD : (D : QutritMatrix)ᴴ*(D : QutritMatrix) = 1 := Unitary.coe_star_mul_self D
  have hulam : act (weightedShift q d) u = lam • u := by
    rw [hgauge,act_smul_matrix]
    congr 1
    change act ((D : QutritMatrix)*shiftMatrix q*(D : QutritMatrix)ᴴ)
      (act (D : QutritMatrix) uniformVector) = _
    rw [act_mul,Matrix.mul_assoc _ _ (D : QutritMatrix),hD,mul_one,← act_mul,
      shift_uniformVector]
  obtain ⟨k,hk⟩ := exists_near_cube_root hW u hu lam
  have hkn : ‖ζ^k.val-lam‖ ≤ 2*μ := by
    rw [← hulam,← act_sub_matrix] at hk
    exact hk.trans ((act_norm_le _ _).trans (by simpa only [hu,mul_one] using hnear))
  let S : QutritMatrix := (D : QutritMatrix)*shiftMatrix q*(D : QutritMatrix)ᴴ
  have hS : ‖S‖ = 1 := by
    rw [norm_unitary_conjugate]
    exact CStarRing.norm_coe_unitary (shiftUnitary q)
  have hT : ‖weightedShift q d-(ζ^k.val) • S‖ ≤ 2*μ := by
    rw [hgauge]
    change ‖lam • S-(ζ^k.val) • S‖ ≤ _
    rw [← sub_smul,norm_smul,hS,mul_one,norm_sub_rev]
    exact hkn
  refine ⟨D,k,diagonal_commutes_clock e ζ,?_⟩
  have ht := dist_triangle W (weightedShift q d) ((ζ^k.val) • S)
  simp only [dist_eq_norm] at ht
  exact ht.trans (by linarith)

end
end AME113Results.QutritShiftGauge
