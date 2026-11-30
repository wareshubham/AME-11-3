import AME113Results.ParentMarginalCoordinates
import AME113Results.ParentPartialTrace
import AME113Results.WeylParseval
import AME113Results.WeylMeasurements
import AME113Results.WeylSpectrum

/-! The actual single-site Weyl trial vectors and their exact total parent
energy. All nine local Weyl labels are included, with zero identity energy. -/

namespace AME113Results.ParentWeylTrials

open OpenQuantumProblem35 Finset AS ParentHamiltonianPhysical ParentMarginalCoordinates
open scoped BigOperators Matrix InnerProductSpace ComplexOrder

noncomputable section

def singleSiteLabel {n : ℕ} (i : Fin n) (u : Trit × Trit) : PauliLabel n :=
  fun j => if j = i then u else 0

def trial {n : ℕ} (ζ : ℂ) (ψ : StateVector n 3) (i : Fin n) (u : Trit × Trit) :
    StateVector n 3 := matrixAct (weylMatrix ζ (singleSiteLabel i u)) ψ

theorem weyl_entry_frame {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (a b c d : Config n 3) :
    (∑ u : PauliLabel n, star (weylMatrix ζ u a b) * weylMatrix ζ u c d) =
      (Fintype.card (Config n 3) : ℂ) * if a = c ∧ b = d then 1 else 0 := by
  classical
  have h := weyl_cross_parseval hζ (Matrix.single c d 1) (Matrix.single a b 1)
  simpa only [Matrix.trace_mul_single, Matrix.conjTranspose_single,
    Matrix.trace_single_mul, Matrix.conjTranspose_apply, star_one, star_star,
    MulOpposite.op_one, one_smul, star_star, Matrix.single_apply,
    mul_comm (weylMatrix ζ _ c d), eq_comm (a := c), eq_comm (a := d), and_comm] using h

theorem localWeyl_frame {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (a b c d : Fin 3) :
    (∑ u : Trit × Trit, star (localWeyl ζ u a b) * localWeyl ζ u c d) =
      (3 : ℂ) * if a = c ∧ b = d then 1 else 0 := by
  have h := weyl_entry_frame hζ (fun _ : Fin 1 => a) (fun _ => b)
    (fun _ => c) (fun _ => d)
  have he := (Equiv.funUnique (Fin 1) (Trit × Trit)).sum_comp
    (fun u => star (localWeyl ζ u a b) * localWeyl ζ u c d)
  simp only [weylMatrix, Fintype.prod_unique, card_config] at h
  simp only [Equiv.funUnique_apply] at he
  rw [← he]
  convert h using 1
  simp [funext_iff]

def localMatrix {n : ℕ} (i : Fin n) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Config n 3) (Config n 3) ℂ :=
  fun x y => if ∀ j, j ≠ i → x j = y j then A (x i) (y i) else 0

theorem weyl_singleSite {n : ℕ} (ζ : ℂ) (i : Fin n) (u : Trit × Trit) :
    weylMatrix ζ (singleSiteLabel i u) = localMatrix i (localWeyl ζ u) := by
  classical
  ext x y
  rw [weylMatrix, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [singleSiteLabel, ↓reduceIte]
  have he (j : Fin n) (hj : j ∈ univ.erase i) :
      localWeyl ζ (if j = i then u else 0) (x j) (y j) =
        if x j = y j then 1 else 0 := by
    rw [if_neg (mem_erase.mp hj).1, localWeyl_zero]
  rw [prod_congr rfl he]
  unfold localMatrix
  by_cases hxy : ∀ j, j ≠ i → x j = y j
  · rw [if_pos hxy]
    have hp : ∏ j ∈ univ.erase i, (if x j = y j then (1 : ℂ) else 0) = 1 := by
      apply prod_eq_one
      intro j hj
      rw [if_pos (hxy j (mem_erase.mp hj).1)]
    rw [hp, mul_one]
  · rw [if_neg hxy]
    push Not at hxy
    obtain ⟨j,hji,hj⟩ := hxy
    have hp : ∏ j ∈ univ.erase i, (if x j = y j then (1 : ℂ) else 0) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hji,mem_univ j⟩) (if_neg hj)
    rw [hp, mul_zero]

theorem sum_fixed_off_site {n : ℕ} (i : Fin n) (x : Config n 3)
    (f : Config n 3 → ℂ) :
    (∑ y, if ∀ j, j ≠ i → y j = x j then f y else 0) =
      ∑ a : Fin 3, f (Function.update x i a) := by
  classical
  rw [← (Equiv.funSplitAt i (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hiff (z : {j : Fin n // j ≠ i} → Fin 3) :
      (∀ j, j ≠ i → (Equiv.funSplitAt i (Fin 3)).symm (a,z) j = x j) ↔
        z = fun j : {j : Fin n // j ≠ i} => x j := by
    constructor
    · intro h
      funext j
      simpa [Equiv.funSplitAt, Equiv.piSplitAt, j.property] using h j j.property
    · rintro rfl j hj
      simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]
  simp_rw [hiff]
  rw [sum_ite_eq', if_pos (mem_univ _)]
  congr 1

end
end AME113Results.ParentWeylTrials
