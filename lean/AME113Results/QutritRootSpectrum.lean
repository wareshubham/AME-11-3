import AME113Results.QutritFrobenius
import AME113Results.Observables
import AME113Results.QutritFourier

/-! Cube-root spectra and residual estimates for actual qutrit operators. -/
namespace AME113Results.QutritRootSpectrum

open QutritTopRay QutritRayGeometry QutritFrobenius Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

def clock (ζ : ℂ) : QutritMatrix := Matrix.diagonal fun i => ζ^i.val

theorem clock_eq_diagonal (ζ : ℂ) : clock ζ = Matrix.diagonal ![1,ζ,ζ^2] := by
  unfold clock
  congr 1
  funext i
  fin_cases i <;> simp

def HasClockSpectrum (ζ : ℂ) (A : QutritMatrix) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
    A = (U : QutritMatrix)*clock ζ*(U : QutritMatrix)ᴴ

theorem act_smul (A : QutritMatrix) (c : ℂ) (u : QutritVector) :
    act A (c • u) = c • act A u := by
  apply PiLp.ext
  intro i
  change (A *ᵥ (c • (u : Fin 3 → ℂ))) i = c * (A *ᵥ u) i
  rw [Matrix.mulVec_smul]
  rfl

theorem act_diagonal (d : Fin 3 → ℂ) (u : QutritVector) (i : Fin 3) :
    act (Matrix.diagonal d) u i = d i * u i := by
  simp [act,Matrix.mulVec_diagonal]

/-- A unit vector's residual controls its distance to some actual eigenvalue. -/
theorem exists_near_eigenvalue (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (d : Fin 3 → ℂ) (u : QutritVector) (hu : ‖u‖ = 1) (z : ℂ) :
    ∃ i : Fin 3, ‖d i-z‖ ≤
      ‖act ((U : QutritMatrix)*Matrix.diagonal d*(U : QutritMatrix)ᴴ) u-z • u‖ := by
  classical
  let v := act (U : QutritMatrix)ᴴ u
  have hv : ‖v‖ = 1 := by
    change ‖act ((star U : Matrix.unitaryGroup (Fin 3) ℂ) : QutritMatrix) u‖ = 1
    rw [act_norm_unitary,hu]
  let w := act (Matrix.diagonal d) v-z • v
  have hw (i : Fin 3) : w i = (d i-z)*v i := by
    change act (Matrix.diagonal d) v i-z*v i = _
    rw [act_diagonal]
    ring
  have hU : (U : QutritMatrix)*(U : QutritMatrix)ᴴ = 1 := Unitary.coe_mul_star_self U
  have huv : act (U : QutritMatrix) v = u := by
    dsimp only [v]
    rw [act_mul,hU,act_one]
  have he : act (U : QutritMatrix) w =
      act ((U : QutritMatrix)*Matrix.diagonal d*(U : QutritMatrix)ᴴ) u-z • u := by
    dsimp only [w]
    rw [act_sub,act_smul,huv]
    congr 1
    dsimp only [v]
    rw [act_mul,act_mul,Matrix.mul_assoc]
  have hnorm : ‖w‖ =
      ‖act ((U : QutritMatrix)*Matrix.diagonal d*(U : QutritMatrix)ᴴ) u-z • u‖ := by
    rw [← he,act_norm_unitary]
  obtain ⟨i,_,hmin⟩ := exists_min_image univ (fun j => ‖d j-z‖) (by simp)
  have hb : ‖d i-z‖^2 ≤ ‖w‖^2 := by
    calc
      ‖d i-z‖^2 = ‖d i-z‖^2 * ‖v‖^2 := by rw [hv]; ring
      _ = ∑ j, ‖d i-z‖^2 * ‖v j‖^2 := by rw [EuclideanSpace.norm_sq_eq,mul_sum]
      _ ≤ ∑ j, ‖d j-z‖^2 * ‖v j‖^2 := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin j (mem_univ _))) (sq_nonneg _)
      _ = ‖w‖^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        apply sum_congr rfl
        intro j _
        rw [hw,norm_mul,mul_pow]
  exact ⟨i,((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hb).trans_eq hnorm⟩

theorem exists_near_cube_root {ζ : ℂ} {A : QutritMatrix} (hA : HasClockSpectrum ζ A)
    (u : QutritVector) (hu : ‖u‖ = 1) (z : ℂ) :
    ∃ i : Fin 3, ‖ζ^i.val-z‖ ≤ ‖act A u-z • u‖ := by
  obtain ⟨U,rfl⟩ := hA
  exact exists_near_eigenvalue U (fun i => ζ^i.val) u hu z

theorem act_diagonal_basisVector (d : Fin 3 → ℂ) (j : Fin 3) :
    act (Matrix.diagonal d) (basisVector j) = d j • basisVector j := by
  apply PiLp.ext
  intro i
  rw [act_diagonal]
  by_cases hij : i = j
  · subst i; rfl
  · simp [basisVector,hij]

theorem exists_clock_eigenvector {ζ : ℂ} {A : QutritMatrix}
    (hA : HasClockSpectrum ζ A) (j : Fin 3) :
    ∃ u : QutritVector, ‖u‖ = 1 ∧ act A u = (ζ^j.val) • u := by
  obtain ⟨U,rfl⟩ := hA
  let u := act (U : QutritMatrix) (basisVector j)
  refine ⟨u,?_,?_⟩
  · exact (act_norm_unitary U _).trans (basisVector_norm j)
  · have hU : (U : QutritMatrix)ᴴ*(U : QutritMatrix) = 1 := Unitary.coe_star_mul_self U
    have hm : ((U : QutritMatrix)*clock ζ*(U : QutritMatrix)ᴴ)*(U : QutritMatrix) =
        (U : QutritMatrix)*clock ζ := by rw [Matrix.mul_assoc, hU, mul_one]
    dsimp only [u]
    rw [act_mul,hm,← act_mul,clock,act_diagonal_basisVector,act_smul]

theorem cube_root_separation {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (i j : Fin 3) (hij : i ≠ j) : ‖ζ^i.val-ζ^j.val‖^2 = 3 := by
  have h01 : ‖1-ζ‖^2 = 3 := by
    have h := ternaryFourier_norm_sq hζ 1 (-1) 0
    norm_num [ternaryFourier, sub_eq_add_neg] at h ⊢
    exact h
  have h02 : ‖1-ζ^2‖^2 = 3 := by
    have h := ternaryFourier_norm_sq hζ 1 0 (-1)
    norm_num [ternaryFourier, sub_eq_add_neg] at h ⊢
    exact h
  have h12 : ‖ζ-ζ^2‖^2 = 3 := by
    have h := ternaryFourier_norm_sq hζ 0 1 (-1)
    norm_num [ternaryFourier, sub_eq_add_neg] at h ⊢
    exact h
  have h10 : ‖ζ-1‖^2 = 3 := by rw [norm_sub_rev]; exact h01
  have h20 : ‖ζ^2-1‖^2 = 3 := by rw [norm_sub_rev]; exact h02
  have h21 : ‖ζ^2-ζ‖^2 = 3 := by rw [norm_sub_rev]; exact h12
  fin_cases i <;> fin_cases j <;> simp_all

theorem clock_unitary {ζ : ℂ} (hζ : ζ^3 = 1) : clock ζ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,clock,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ (by decide)
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    have hz := Complex.mul_conj' (ζ^i.val)
    simpa [norm_pow,hn,mul_comm] using hz
  · simp [hij]

theorem hasClockSpectrum_unitary {ζ : ℂ} (hζ : ζ^3 = 1) {A : QutritMatrix}
    (hA : HasClockSpectrum ζ A) : A ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  obtain ⟨U,rfl⟩ := hA
  exact mul_mem (mul_mem U.property (clock_unitary hζ)) ((star U : Matrix.unitaryGroup (Fin 3) ℂ).property)

end
end AME113Results.QutritRootSpectrum
