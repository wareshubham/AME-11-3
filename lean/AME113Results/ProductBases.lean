import AME113Results.DiagonalReductions
import AME113Results.SupportGap

/-! Product-basis change preserves the AME predicate used by problem 35. -/

namespace AME113Results

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

abbrev QutritMatrix := Matrix (Fin 3) (Fin 3) ℂ

/-- Finite unitary basis changes, in a convention where transformed amplitudes are (Uψ). -/
def IsQutritUnitary (U : QutritMatrix) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- The Kronecker product of local basis changes, indexed by configurations. -/
def productMatrix {n : ℕ} (U : Fin n → QutritMatrix) :
    Matrix (Config n 3) (Config n 3) ℂ :=
  fun x y => ∏ i, U i (x i) (y i)

lemma productIndicator {n : ℕ} (x y : Config n 3) :
    (∏ i, (if x i = y i then 1 else 0 : ℂ)) = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem productMatrix_col_unitary {n : ℕ} (U : Fin n → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) : (productMatrix U)ᴴ * productMatrix U = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, productMatrix, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : Fin 3) => star (U i z (x i)) * U i z (y i))]
  have ho (i : Fin n) :
      ∑ z : Fin 3, star (U i z (x i)) * U i z (y i) = if x i = y i then 1 else 0 := by
    have h := congrFun (congrFun (hU i).2 (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [ho]
  exact (productIndicator x y).trans Matrix.one_apply.symm

theorem productMatrix_row_unitary {n : ℕ} (U : Fin n → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) : productMatrix U * (productMatrix U)ᴴ = 1 := by
  classical
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, productMatrix, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (z : Fin 3) => U i (x i) z * star (U i (y i) z))]
  have ho (i : Fin n) :
      ∑ z : Fin 3, U i (x i) z * star (U i (y i) z) = if x i = y i then 1 else 0 := by
    have h := congrFun (congrFun (hU i).1 (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [ho]
  exact (productIndicator x y).trans Matrix.one_apply.symm

/-- Express the state in a new local product basis. -/
noncomputable def productBasisTransform {n : ℕ} (U : Fin n → QutritMatrix)
    (ψ : StateVector n 3) : StateVector n 3 :=
  mkStateVector fun x => ∑ y, productMatrix U x y * ψ y

private def rowMatrices (π : Equiv.Perm (Fin 11)) (U : Fin 11 → QutritMatrix) :
    Fin 5 → QutritMatrix :=
  fun i => U (π.symm (leftIndex (by norm_num : 5 ≤ 11) i))

private def colMatrices (π : Equiv.Perm (Fin 11)) (U : Fin 11 → QutritMatrix) :
    Fin 6 → QutritMatrix :=
  fun i => U (π.symm (rightIndex (by norm_num : 5 ≤ 11) i))

lemma productMatrix_factor (U : Fin 11 → QutritMatrix) (π : Equiv.Perm (Fin 11))
    (a b : Config 5 3) (z w : Config 6 3) :
    productMatrix U (AME113.splitEquiv π (a,z)) (AME113.splitEquiv π (b,w)) =
      productMatrix (rowMatrices π U) a b * productMatrix (colMatrices π U) z w := by
  classical
  change (∏ i : Fin 11, U i (AME113.splitEquiv π (a,z) i) (AME113.splitEquiv π (b,w) i)) = _
  rw [← π.symm.prod_comp (fun i => U i (AME113.splitEquiv π (a,z) i)
    (AME113.splitEquiv π (b,w) i))]
  rw [Fin.prod_univ_add (a := 5) (b := 6)]
  congr 1
  · apply prod_congr rfl
    intro i _
    have hi : Fin.castAdd 6 i = leftIndex (by norm_num : 5 ≤ 11) i := rfl
    simp [rowMatrices, AME113.splitEquiv_apply, permuteConfig, hi]
  · apply prod_congr rfl
    intro i _
    have hi : Fin.natAdd 5 i = rightIndex (by norm_num : 5 ≤ 11) i := by
      apply Fin.ext
      simp [rightIndex, Nat.add_comm]
    simp [colMatrices, AME113.splitEquiv_apply, permuteConfig, hi]

private theorem transformed_cut (U : Fin 11 → QutritMatrix) (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) :
    cutMatrix (productBasisTransform U ψ) π =
      productMatrix (rowMatrices π U) * cutMatrix ψ π * (productMatrix (colMatrices π U))ᵀ := by
  classical
  ext a z
  change (∑ y, productMatrix U (AME113.splitEquiv π (a,z)) y * ψ y) = _
  rw [AME113.sum_split π]
  simp_rw [productMatrix_factor]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cutMatrix]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun b _ => by ring

private theorem transformed_cut_isometry {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (U : Fin 11 → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i))
    (π : Equiv.Perm (Fin 11)) :
    let C := cutMatrix (productBasisTransform U ψ) π
    C * Cᴴ = (243 : ℂ)⁻¹ • (1 : Matrix (Config 5 3) (Config 5 3) ℂ) := by
  classical
  dsimp
  let A := productMatrix (rowMatrices π U)
  let B := productMatrix (colMatrices π U)
  let C := cutMatrix ψ π
  have hA : A * Aᴴ = 1 := productMatrix_row_unitary _ fun i => hU _
  have hBT : Bᵀ * (Bᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose (productMatrix_col_unitary (colMatrices π U) fun i => hU _)
    simpa [Matrix.transpose_mul, Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose] using h
  have hC : C * Cᴴ = (243 : ℂ)⁻¹ • (1 : Matrix (Config 5 3) (Config 5 3) ℂ) := by
    ext a b
    simp only [C, Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [AME113.ame_entry hψ]
    split_ifs <;> simp
  rw [transformed_cut]
  change (A * C * Bᵀ) * (A * C * Bᵀ)ᴴ = _
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = A * (C * (Bᵀ * (Bᵀ)ᴴ) * Cᴴ) * Aᴴ := by simp [Matrix.mul_assoc]
    _ = _ := by
      rw [hBT, Matrix.mul_one, hC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hA]

/-- Arbitrary independent unitary changes of qutrit bases preserve AME. -/
theorem isAME_productBasisTransform {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (U : Fin 11 → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i)) :
    IsAME (productBasisTransform U ψ) := by
  classical
  let φ := productBasisTransform U ψ
  have hentries (π : Equiv.Perm (Fin 11)) (a b : Config 5 3) :
      ∑ z : Config 6 3, φ (AME113.splitEquiv π (a,z)) *
        star (φ (AME113.splitEquiv π (b,z))) =
      if a = b then (243 : ℂ)⁻¹ else 0 := by
    have h := congrFun (congrFun (transformed_cut_isometry hψ U hU π) a) b
    simpa [φ, Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite] using h
  change IsAME φ
  constructor
  · have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ x : Config 11 3, ‖φ x‖ ^ 2) = 1
      rw [AME113.sum_split (Equiv.refl (Fin 11))]
      have hr (a : Config 5 3) : ∑ z : Config 6 3,
          ‖φ (AME113.splitEquiv (Equiv.refl (Fin 11)) (a,z))‖ ^ 2 = 1/243 := by
        have h := hentries (Equiv.refl (Fin 11)) a a
        simp only [if_true, AME113.mul_star_self_eq, ← Complex.ofReal_sum] at h
        exact_mod_cast (show
          (↑(∑ z : Config 6 3, ‖φ (AME113.splitEquiv (Equiv.refl (Fin 11)) (a,z))‖ ^ 2) : ℂ) =
            ((1/243 : ℝ) : ℂ) by simpa using h)
      simp_rw [hr]
      norm_num [card_config]
    show ‖φ‖ = 1
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hsq)
  · intro π
    apply Matrix.ext
    intro a b
    change _ = maximallyMixed 5 3 a b
    rw [maximallyMixed_apply, card_config]
    exact hentries π a b

/-- The 729-or-761 dichotomy holds in every orthonormal product basis. -/
theorem ame_11_3_product_basis_support_gap {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (U : Fin 11 → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i)) :
    {x : Word | productBasisTransform U ψ x ≠ 0}.ncard = 729 ∨
      761 ≤ {x : Word | productBasisTransform U ψ x ≠ 0}.ncard :=
  ame_11_3_support_gap (isAME_productBasisTransform hψ U hU)

end AME113Results
