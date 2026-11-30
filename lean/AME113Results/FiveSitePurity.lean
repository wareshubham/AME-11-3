import AME113Results.WeylParseval
import AME113Results.WeylSpectrum
import AME113Results.ProductBases

/-!
# Actual five-site purity and physical Weyl expectations

This file defines the reduced density matrix by a partial trace of the state
amplitudes and identifies its purity with the Weyl sum.  No AME condition is
needed for the identity or for the quantitative lower bound.
-/

namespace AME113Results.FiveSitePurity

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

set_option maxRecDepth 4096

noncomputable section

def fiveMarginal (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    Matrix (Config 5 3) (Config 5 3) ℂ :=
  fun a b => ∑ z : Config 6 3,
    ψ (AME113.splitEquiv π (a, z)) * star (ψ (AME113.splitEquiv π (b, z)))

theorem fiveMarginal_hermitian (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    (fiveMarginal ψ π)ᴴ = fiveMarginal ψ π := by
  ext a b
  simp only [Matrix.conjTranspose_apply, fiveMarginal, star_sum, star_mul, star_star]

def fivePurityDefect (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) : ℝ :=
  243 * (Matrix.trace (fiveMarginal ψ π * fiveMarginal ψ π)).re - 1

theorem expectation_embedFive_trace (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) (O : Matrix (Config 5 3) (Config 5 3) ℂ) :
    expectation ψ (embedFive π O) = Matrix.trace (O * fiveMarginal ψ π) := by
  classical
  unfold expectation
  rw [AME113.sum_split π]
  simp_rw [AME113.sum_split π (fun y => star (ψ _) * embedFive π O _ y * ψ y)]
  simp only [embedFive, Equiv.symm_apply_apply]
  calc
    _ = ∑ a : Config 5 3, ∑ b : Config 5 3, O a b *
        ∑ z : Config 6 3, ψ (AME113.splitEquiv π (b, z)) *
          star (ψ (AME113.splitEquiv π (a, z))) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single z]
      · rw [if_pos rfl]
        ring
      · intro w _ hw
        rw [if_neg hw.symm, mul_zero, zero_mul]
      · simp
    _ = _ := rfl

theorem fiveMarginal_trace (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    Matrix.trace (fiveMarginal ψ π) = (‖ψ‖^2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, AME113.sum_split π]
  simp only [fiveMarginal, Matrix.trace, Matrix.diag,
    Complex.ofReal_sum, Complex.ofReal_pow, AME113.mul_star_self_eq]

theorem embedFive_conjTranspose (π : Equiv.Perm (Fin 11))
    (O : Matrix (Config 5 3) (Config 5 3) ℂ) :
    embedFive π Oᴴ = (embedFive π O)ᴴ := by
  classical
  ext x y
  simp [embedFive, Matrix.conjTranspose_apply, eq_comm]
  split_ifs <;> simp

theorem trace_adjoint_fiveMarginal (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) (O : Matrix (Config 5 3) (Config 5 3) ℂ) :
    Matrix.trace (Oᴴ * fiveMarginal ψ π) =
      star (expectation ψ (embedFive π O)) := by
  rw [← expectation_embedFive_trace, embedFive_conjTranspose, expectation_adjoint]

theorem fiveMarginal_purity_frobenius (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) :
    (Matrix.trace (fiveMarginal ψ π * fiveMarginal ψ π)).re =
      ∑ a, ∑ b, ‖fiveMarginal ψ π a b‖^2 := by
  have hh := fiveMarginal_hermitian ψ π
  have he (a b : Config 5 3) :
      fiveMarginal ψ π b a = star (fiveMarginal ψ π a b) := by
    exact (congrFun (congrFun hh b) a).symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [he a b, AME113.mul_star_self_eq]
  rfl

/-- Weyl Parseval for an actual reduced density matrix. -/
theorem fiveMarginal_weyl_parseval {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    (∑ v : PauliLabel 5, ‖expectation ψ (embedFive π (weylMatrix ζ v))‖^2) =
      243 * (Matrix.trace (fiveMarginal ψ π * fiveMarginal ψ π)).re := by
  have h := weyl_parseval hζ (fiveMarginal ψ π)
  simp only [trace_adjoint_fiveMarginal, norm_star] at h
  rw [fiveMarginal_purity_frobenius]
  simpa [Config, Fintype.card_fun] using h

theorem embedFive_one (π : Equiv.Perm (Fin 11)) :
    embedFive π (1 : Matrix (Config 5 3) (Config 5 3) ℂ) = 1 := by
  classical
  ext x y
  obtain ⟨⟨a, z⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
  obtain ⟨⟨b, w⟩, rfl⟩ := (AME113.splitEquiv π).surjective y
  by_cases hab : a = b <;> by_cases hzw : z = w <;>
    simp [embedFive, Matrix.one_apply, Prod.ext_iff, hab, hzw]

/-- The identity term contributes exactly one for a normalized state. -/
theorem five_weyl_identity (ψ : StateVector 11 3) (hψ : IsNormalized ψ)
    (π : Equiv.Perm (Fin 11)) (ζ : ℂ) :
    ‖expectation ψ (embedFive π (weylMatrix ζ (0 : PauliLabel 5)))‖^2 = 1 := by
  rw [weyl_identity, expectation_embedFive_trace, Matrix.one_mul,
    fiveMarginal_trace, hψ]
  norm_num

/-- Exact physical purity formula with the identity term removed. -/
theorem fivePurityDefect_eq_weyl_sum {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector 11 3) (hψ : IsNormalized ψ) (π : Equiv.Perm (Fin 11)) :
    fivePurityDefect ψ π =
      ∑ v ∈ (univ : Finset (PauliLabel 5)).erase 0,
        ‖expectation ψ (embedFive π (weylMatrix ζ v))‖^2 := by
  classical
  have h := sum_erase_add (s := (univ : Finset (PauliLabel 5)))
    (f := fun v => ‖expectation ψ (embedFive π (weylMatrix ζ v))‖^2)
    (mem_univ (0 : PauliLabel 5))
  rw [five_weyl_identity ψ hψ, fiveMarginal_weyl_parseval hζ] at h
  unfold fivePurityDefect
  linarith

theorem embedFive_smul (π : Equiv.Perm (Fin 11)) (z : ℂ)
    (O : Matrix (Config 5 3) (Config 5 3) ℂ) :
    embedFive π (z • O) = z • embedFive π O := by
  classical
  ext x y
  simp only [embedFive, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem embedFive_weyl_neg_norm {ζ : ℂ} (hζ : ζ^3 = 1)
    (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) (v : PauliLabel 5) :
    ‖expectation ψ (embedFive π (weylMatrix ζ (-v)))‖ =
      ‖expectation ψ (embedFive π (weylMatrix ζ v))‖ := by
  have h := congrArg (fun M => ‖expectation ψ M‖)
    (embedFive_conjTranspose π (weylMatrix ζ v))
  rw [weyl_conjTranspose hζ, embedFive_smul, expectation_smul, norm_mul,
    ternaryCharacter_norm hζ, one_mul, expectation_adjoint, norm_star] at h
  exact h

theorem pauli_ne_neg_of_ne_zero {n : ℕ} {v : PauliLabel n} (hv : v ≠ 0) :
    v ≠ -v := by
  intro he
  apply hv
  funext i
  have hi := congrFun he i
  exact (by decide : ∀ a : Trit × Trit, a = -a → a = 0) (v i) hi

/-- Both nonzero labels of a ternary Weyl ray contribute to the actual
normalized five-site purity defect. -/
theorem fivePurityDefect_two_ray_lower {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector 11 3) (hψ : IsNormalized ψ) (π : Equiv.Perm (Fin 11))
    (v : PauliLabel 5) (hv : v ≠ 0) {ε : ℝ}
    (hε : ε ≤ ‖expectation ψ (embedFive π (weylMatrix ζ v))‖^2) :
    2 * ε ≤ fivePurityDefect ψ π := by
  classical
  let w (a : PauliLabel 5) := ‖expectation ψ (embedFive π (weylMatrix ζ a))‖^2
  have hvn : v ≠ -v := pauli_ne_neg_of_ne_zero hv
  have hs : ({v, -v} : Finset (PauliLabel 5)) ⊆ univ.erase 0 := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_erase.mpr ⟨hv, mem_univ _⟩
    · have ha' := mem_singleton.mp ha
      subst a
      exact mem_erase.mpr ⟨neg_ne_zero.mpr hv, mem_univ _⟩
  have hle : (∑ a ∈ ({v, -v} : Finset (PauliLabel 5)), w a) ≤
      ∑ a ∈ univ.erase 0, w a :=
    sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => sq_nonneg _)
  have hn : w (-v) = w v := by
    unfold w
    rw [embedFive_weyl_neg_norm hζ.pow_eq_one]
  rw [sum_pair hvn, hn] at hle
  rw [fivePurityDefect_eq_weyl_sum hζ ψ hψ π]
  change 2 * ε ≤ ∑ a ∈ univ.erase 0, w a
  change ε ≤ w v at hε
  linarith

def rowLabel (π : Equiv.Perm (Fin 11)) (v : PauliLabel 11) : PauliLabel 5 :=
  fun j => v (π.symm (leftIndex (by norm_num : 5 ≤ 11) j))

def columnLabel (π : Equiv.Perm (Fin 11)) (v : PauliLabel 11) : PauliLabel 6 :=
  fun j => v (π.symm (rightIndex (by norm_num : 5 ≤ 11) j))

theorem weyl_factor (ζ : ℂ) (v : PauliLabel 11) (π : Equiv.Perm (Fin 11))
    (a b : Config 5 3) (z w : Config 6 3) :
    weylMatrix ζ v (AME113.splitEquiv π (a,z)) (AME113.splitEquiv π (b,w)) =
      weylMatrix ζ (rowLabel π v) a b * weylMatrix ζ (columnLabel π v) z w := by
  classical
  change (∏ i : Fin 11, localWeyl ζ (v i) (AME113.splitEquiv π (a,z) i)
    (AME113.splitEquiv π (b,w) i)) = _
  rw [← π.symm.prod_comp (fun i => localWeyl ζ (v i) (AME113.splitEquiv π (a,z) i)
    (AME113.splitEquiv π (b,w) i))]
  rw [Fin.prod_univ_add (a := 5) (b := 6)]
  congr 1
  · apply prod_congr rfl
    intro i _
    have hi : Fin.castAdd 6 i = leftIndex (by norm_num : 5 ≤ 11) i := rfl
    simp [rowLabel, AME113.splitEquiv_apply, permuteConfig, hi]
  · apply prod_congr rfl
    intro i _
    have hi : Fin.natAdd 5 i = rightIndex (by norm_num : 5 ≤ 11) i := by
      apply Fin.ext
      simp [rightIndex, Nat.add_comm]
    simp [columnLabel, AME113.splitEquiv_apply, permuteConfig, hi]

/-- Every nonzero weight-at-most-five physical label is a nonzero observable
on one of the actual five-site marginals. -/
theorem low_weight_weyl_embeds (ζ : ℂ) (v : PauliLabel 11)
    (hv : v ≠ 0) (hw : pauliWeight v ≤ 5) :
    ∃ (π : Equiv.Perm (Fin 11)) (u : PauliLabel 5),
      u ≠ 0 ∧ weylMatrix ζ v = embedFive π (weylMatrix ζ u) := by
  classical
  let S : Finset (Fin 11) := univ.filter fun i => v i ≠ 0
  have hS : S.card = pauliWeight v := by
    rw [pauliWeight, show S.card = ∑ _i ∈ S, (1 : ℕ) by simp,
      show S = _ from rfl, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : v i = 0 <;> simp [h]
  obtain ⟨T, hST, hcard⟩ := Finset.exists_superset_card_eq (s := S)
    (n := 5) (hS ▸ hw) (by simp)
  obtain ⟨π, hπ⟩ := AME113.exists_perm_of_card_eq_five T hcard
  have htail : columnLabel π v = 0 := by
    funext i
    change v (π.symm (rightIndex (by norm_num : 5 ≤ 11) i)) = 0
    by_contra h
    have hp := (hπ _).2 (hST (mem_filter.mpr ⟨mem_univ _, h⟩))
    simp [rightIndex] at hp
  have hrow : rowLabel π v ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hp := (hπ _).2 (hST (mem_filter.mpr ⟨mem_univ _, hi⟩))
    let j : Fin 5 := ⟨(π i).val, hp⟩
    have hj : leftIndex (by norm_num : 5 ≤ 11) j = π i := Fin.ext rfl
    have hh := congrFun h j
    apply hi
    simpa [rowLabel, hj] using hh
  refine ⟨π, rowLabel π v, hrow, ?_⟩
  ext x y
  obtain ⟨⟨a,z⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
  obtain ⟨⟨b,w⟩, rfl⟩ := (AME113.splitEquiv π).surjective y
  rw [weyl_factor, htail, weyl_identity]
  by_cases hzw : z = w <;> simp [embedFive, Matrix.one_apply, hzw]

/-- The physical lower-bound step used by TP-08: a low-weight Weyl value
forces a quantitative defect of a five-site reduced density matrix. -/
theorem exists_fivePurityDefect_lower {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector 11 3) (hψ : IsNormalized ψ) (v : PauliLabel 11)
    (hv : v ≠ 0) (hw : pauliWeight v ≤ 5) {ε : ℝ}
    (hε : ε ≤ ‖expectation ψ (weylMatrix ζ v)‖^2) :
    ∃ π : Equiv.Perm (Fin 11), 2 * ε ≤ fivePurityDefect ψ π := by
  obtain ⟨π, u, hu, he⟩ := low_weight_weyl_embeds ζ v hv hw
  refine ⟨π, fivePurityDefect_two_ray_lower hζ ψ hψ π u hu ?_⟩
  rwa [← he]

def localRowMatrices (π : Equiv.Perm (Fin 11)) (U : Fin 11 → QutritMatrix) :
    Fin 5 → QutritMatrix :=
  fun i => U (π.symm (leftIndex (by norm_num : 5 ≤ 11) i))

def localColumnMatrices (π : Equiv.Perm (Fin 11)) (U : Fin 11 → QutritMatrix) :
    Fin 6 → QutritMatrix :=
  fun i => U (π.symm (rightIndex (by norm_num : 5 ≤ 11) i))

theorem transformed_cut (U : Fin 11 → QutritMatrix) (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) :
    cutMatrix (productBasisTransform U ψ) π =
      productMatrix (localRowMatrices π U) * cutMatrix ψ π *
        (productMatrix (localColumnMatrices π U))ᵀ := by
  classical
  ext a z
  change (∑ y, productMatrix U (AME113.splitEquiv π (a,z)) y * ψ y) = _
  rw [AME113.sum_split π]
  simp_rw [productMatrix_factor]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cutMatrix]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  change productMatrix (localRowMatrices π U) a b *
    productMatrix (localColumnMatrices π U) z w * ψ (AME113.splitEquiv π (b,w)) = _
  ring

theorem fiveMarginal_eq_cut (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    fiveMarginal ψ π = cutMatrix ψ π * (cutMatrix ψ π)ᴴ := by
  ext a b
  simp only [fiveMarginal, Matrix.mul_apply, Matrix.conjTranspose_apply, cutMatrix]

/-- Physical local unitaries conjugate the actual reduced density matrix. -/
theorem fiveMarginal_local_unitary (U : Fin 11 → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) :
    fiveMarginal (productBasisTransform U ψ) π =
      productMatrix (localRowMatrices π U) * fiveMarginal ψ π *
        (productMatrix (localRowMatrices π U))ᴴ := by
  classical
  let A := productMatrix (localRowMatrices π U)
  let B := productMatrix (localColumnMatrices π U)
  let C := cutMatrix ψ π
  have hBT : Bᵀ * (Bᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose
      (productMatrix_col_unitary (localColumnMatrices π U) fun i => hU _)
    simpa [B, Matrix.transpose_mul, Matrix.conjTranspose_transpose,
      Matrix.transpose_conjTranspose] using h
  rw [fiveMarginal_eq_cut, transformed_cut, fiveMarginal_eq_cut]
  change (A * C * Bᵀ) * (A * C * Bᵀ)ᴴ = A * (C * Cᴴ) * Aᴴ
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = A * (C * (Bᵀ * (Bᵀ)ᴴ) * Cᴴ) * Aᴴ := by simp [Matrix.mul_assoc]
    _ = _ := by rw [hBT, Matrix.mul_one]

/-- The quantitative five-site defect is invariant under arbitrary physical
local unitary changes, without any AME assumption. -/
theorem fivePurityDefect_local_unitary (U : Fin 11 → QutritMatrix)
    (hU : ∀ i, IsQutritUnitary (U i)) (ψ : StateVector 11 3)
    (π : Equiv.Perm (Fin 11)) :
    fivePurityDefect (productBasisTransform U ψ) π = fivePurityDefect ψ π := by
  let A := productMatrix (localRowMatrices π U)
  let R := fiveMarginal ψ π
  have hA : Aᴴ * A = 1 := productMatrix_col_unitary _ fun i => hU _
  unfold fivePurityDefect
  rw [fiveMarginal_local_unitary U hU]
  have he : (A * R * Aᴴ) * (A * R * Aᴴ) = A * (R * R) * Aᴴ := by
    calc
      _ = A * R * (Aᴴ * A) * R * Aᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  change 243 * (Matrix.trace ((A * R * Aᴴ) * (A * R * Aᴴ))).re - 1 = _
  rw [he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hA, Matrix.one_mul]

end

end AME113Results.FiveSitePurity
