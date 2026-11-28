import AME113Results.DeterministicExtensions
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

namespace AME113Results

open OpenQuantumProblem35 Finset
open scoped Matrix BigOperators

noncomputable def cutMatrix (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    Matrix (Config 5 3) (Config 6 3) ℂ :=
  fun a z => ψ (AME113.splitEquiv π (a,z))

private noncomputable def cutGram (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    Matrix (Config 6 3) (Config 6 3) ℂ :=
  (cutMatrix ψ π)ᴴ * cutMatrix ψ π

/-- The six-site marginal on the last six coordinates of a cut is diagonal
in the product basis. The conjugated Gram encodes the same diagonality. -/
def DiagonalSixReduction (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) : Prop :=
  ∀ z w : Config 6 3, z ≠ w → cutGram ψ π z w = 0

private def columnIndex (π : Equiv.Perm (Fin 11)) (x : Config 11 3) : Config 6 3 :=
  ((AME113.splitEquiv π).symm x).2

private noncomputable def columnMass (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (z : Config 6 3) : ℝ :=
  ∑ a : Config 5 3, ‖ψ (AME113.splitEquiv π (a,z))‖ ^ 2

private theorem cut_isometry {ψ : StateVector 11 3} (hψ : IsAME ψ) (π : Equiv.Perm (Fin 11)) :
    cutMatrix ψ π * (cutMatrix ψ π)ᴴ =
      (243 : ℂ)⁻¹ • (1 : Matrix (Config 5 3) (Config 5 3) ℂ) := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [AME113.ame_entry hψ]
  split_ifs <;> simp

private theorem gram_mul {ψ : StateVector 11 3} (hψ : IsAME ψ) (π : Equiv.Perm (Fin 11)) :
    cutGram ψ π * cutGram ψ π = (243 : ℂ)⁻¹ • cutGram ψ π := by
  calc
    _ = (cutMatrix ψ π)ᴴ * (cutMatrix ψ π * (cutMatrix ψ π)ᴴ) * cutMatrix ψ π := by
      simp [cutGram, Matrix.mul_assoc]
    _ = _ := by
      rw [cut_isometry hψ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      rfl

private theorem gram_diag (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) (z : Config 6 3) :
    cutGram ψ π z z = (columnMass ψ π z : ℂ) := by
  simp only [cutGram, Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix, columnMass,
    Complex.ofReal_sum]
  exact sum_congr rfl fun a _ => by rw [mul_comm, AME113.mul_star_self_eq]

private theorem columnMass_at_support {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {π : Equiv.Perm (Fin 11)} (hdiag : DiagonalSixReduction ψ π)
    {x : Config 11 3} (hx : ψ x ≠ 0) :
    columnMass ψ π (columnIndex π x) = 1/243 := by
  classical
  let z := columnIndex π x
  have hpos : 0 < columnMass ψ π z := by
    unfold columnMass
    apply sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨((AME113.splitEquiv π).symm x).1, mem_univ _, ?_⟩
    change 0 < ‖ψ (AME113.splitEquiv π
      (((AME113.splitEquiv π).symm x).1, ((AME113.splitEquiv π).symm x).2))‖ ^ 2
    simp only [Prod.eta, Equiv.apply_symm_apply]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hnonzero : cutGram ψ π z z ≠ 0 := by
    rw [gram_diag]
    exact_mod_cast hpos.ne'
  have hterm : (cutGram ψ π * cutGram ψ π) z z =
      cutGram ψ π z z * cutGram ψ π z z := by
    rw [Matrix.mul_apply, sum_eq_single z]
    · intro w _ hw
      rw [hdiag _ _ hw.symm, zero_mul]
    · simp
  have hGram := congrFun (congrFun (gram_mul hψ π) z) z
  rw [hterm, Matrix.smul_apply, smul_eq_mul] at hGram
  have hvalue := mul_right_cancel₀ hnonzero hGram
  rw [gram_diag] at hvalue
  change columnMass ψ π z = 1/243
  exact_mod_cast (show (columnMass ψ π z : ℂ) = ((1 / 243 : ℝ) : ℂ) by
    rw [hvalue]
    norm_num)

private theorem mass_by_column (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) (z : Config 6 3) :
    (∑ x : Config 11 3, if columnIndex π x = z then ‖ψ x‖ ^ 2 else 0) =
      columnMass ψ π z := by
  rw [AME113.sum_split π]
  simp only [columnIndex, Equiv.symm_apply_apply]
  rw [sum_comm]
  simp [columnMass]

private theorem same_column_agrees {π : Equiv.Perm (Fin 11)} {x y : Config 11 3}
    (h : columnIndex π x = columnIndex π y) {k : Fin 11} (hk : 5 ≤ (π k).val) :
    x k = y k := by
  have hx := congrFun ((AME113.splitEquiv π).apply_symm_apply x) k
  have hy := congrFun ((AME113.splitEquiv π).apply_symm_apply y) k
  change permuteConfig π
    (combineFirst (n := 11) (d := 3) 5 (by norm_num)
      ((AME113.splitEquiv π).symm x).1 (columnIndex π x)) k = x k at hx
  change permuteConfig π
    (combineFirst (n := 11) (d := 3) 5 (by norm_num)
      ((AME113.splitEquiv π).symm y).1 (columnIndex π y)) k = y k at hy
  simp only [permuteConfig, combineFirst, not_lt.mpr hk] at hx hy
  rw [← hx, ← hy]
  exact congrFun h _

private theorem diagonal_extension_deterministic {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {π : Equiv.Perm (Fin 11)} (hdiag : DiagonalSixReduction ψ π)
    {j : Fin 11} (hB : ∀ i ∈ baseSites, 5 ≤ (π i).val) (hj : 5 ≤ (π j).val)
    {x y : Config 11 3} (hx : ψ x ≠ 0) (hy : ψ y ≠ 0)
    (hxy : ∀ i ∈ baseSites, x i = y i) : x j = y j := by
  classical
  by_contra hn
  have hd : columnIndex π x ≠ columnIndex π y := fun h => hn (same_column_agrees h hj)
  have hm₁ := columnMass_at_support hψ hdiag hx
  have hm₂ := columnMass_at_support hψ hdiag hy
  rw [← mass_by_column] at hm₁ hm₂
  have hm := AME113.marginal_eq_of_card_eq_five hψ baseSites (by decide) x
  have hle :
      (∑ w : Config 11 3, if columnIndex π w = columnIndex π x then ‖ψ w‖ ^ 2 else 0) +
      (∑ w : Config 11 3, if columnIndex π w = columnIndex π y then ‖ψ w‖ ^ 2 else 0) ≤
        ∑ w : Config 11 3, if ∀ i ∈ baseSites, w i = x i then ‖ψ w‖ ^ 2 else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro w _
    by_cases hwx : columnIndex π w = columnIndex π x
    · have hwy : columnIndex π w ≠ columnIndex π y := fun h => hd (hwx.symm.trans h)
      have hw : ∀ i ∈ baseSites, w i = x i := fun i hi => same_column_agrees hwx (hB i hi)
      simp only [if_pos hwx, if_neg hwy, if_pos hw, add_zero, le_refl]
    · by_cases hwy : columnIndex π w = columnIndex π y
      · have hw : ∀ i ∈ baseSites, w i = x i := fun i hi =>
          (same_column_agrees hwy (hB i hi)).trans (hxy i hi).symm
        simp only [if_neg hwx, if_pos hwy, if_pos hw, zero_add, le_refl]
      · simp [hwx, hwy]
        split_ifs <;> positivity
  rw [hm₁, hm₂, hm] at hle
  norm_num at hle

/-- Three diagonal six-site marginals cannot extend the same five-site base.
This version uses the canonical base and extra sites, with each cut given by a permutation. -/
theorem no_three_diagonal_reductions {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (hcuts : ∀ j ∈ extensionSites, ∃ π : Equiv.Perm (Fin 11),
      DiagonalSixReduction ψ π ∧ (∀ i ∈ baseSites, 5 ≤ (π i).val) ∧ 5 ≤ (π j).val) :
    False := by
  apply no_three_deterministic_extensions hψ
  intro x y hx hy hxy j hj
  obtain ⟨π, hd, hB, hj'⟩ := hcuts j hj
  exact diagonal_extension_deterministic hψ hd hB hj' hx hy hxy

end AME113Results
