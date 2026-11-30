import AME113Results.ParentLocalTwirl

/-! The two exact one-site twirls of the physical six-site parent projections. -/

namespace AME113Results.ParentWeylTrials

open OpenQuantumProblem35 Finset AS ParentHamiltonianPhysical ParentMarginalCoordinates
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem liftReduced_pinned {n : ℕ} (S : Finset (Fin n)) (ψ : StateVector n 3)
    (x y : Config n 3) :
    liftReduced S ψ x y = if ∀ j, j ∉ S → x j = y j then pinnedEntry S ψ x y else 0 := by
  classical
  have hc : ((fun j : (Sᶜ : Finset (Fin n)) => x j) =
      fun j : (Sᶜ : Finset (Fin n)) => y j) ↔
      ∀ j, j ∉ S → x j = y j := by
    constructor
    · intro h j hj
      exact congrFun h ⟨j,mem_compl.mpr hj⟩
    · intro h
      funext j
      exact h j (mem_compl.mp j.property)
  simp only [liftReduced, liftLocal, hc, pinnedEntry_eq_reduced]

theorem liftReduced_trace_mem {n : ℕ} (S : Finset (Fin n)) (ψ : StateVector n 3)
    (i : Fin n) (hi : i ∈ S) (x y : Config n 3) :
    (∑ a : Fin 3, liftReduced S ψ (Function.update x i a) (Function.update y i a)) =
      if ∀ j, j ∉ S → x j = y j then pinnedEntry (S.erase i) ψ x y else 0 := by
  classical
  have hc (a : Fin 3) :
      (∀ j, j ∉ S → Function.update x i a j = Function.update y i a j) ↔
      ∀ j, j ∉ S → x j = y j := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    simp [Function.update_of_ne hji]
  simp_rw [liftReduced_pinned, hc]
  by_cases hxy : ∀ j, j ∉ S → x j = y j
  · simp only [if_pos hxy]
    have h := ParentPartialTrace.crossPinned_insert_trace (S.erase i) (notMem_erase i S)
      (ψ : Config n 3 → ℂ) ψ x y
    rw [insert_erase hi] at h
    exact h.symm
  · simp [hxy]

theorem liftReduced_update_not_mem {n : ℕ} (S : Finset (Fin n)) (ψ : StateVector n 3)
    (i : Fin n) (hi : i ∉ S) (x y : Config n 3) (hxy : x i = y i) (a : Fin 3) :
    liftReduced S ψ (Function.update x i a) (Function.update y i a) =
      liftReduced S ψ x y := by
  classical
  have hc :
      (∀ j, j ∉ S → Function.update x i a j = Function.update y i a j) ↔
      ∀ j, j ∉ S → x j = y j := by
    constructor
    · intro h j hj
      by_cases hji : j = i
      · simpa [hji] using hxy
      · simpa [Function.update_of_ne hji] using h j hj
    · intro h j hj
      by_cases hji : j = i
      · simp [hji]
      · simpa [Function.update_of_ne hji] using h j hj
  have hx : (fun j : S => Function.update x i a j) = fun j : S => x j := by
    funext j
    have hji : (j : Fin n) ≠ i := fun h => hi (h ▸ j.property)
    exact Function.update_of_ne hji _ _
  have hy : (fun j : S => Function.update y i a j) = fun j : S => y j := by
    funext j
    have hji : (j : Fin n) ≠ i := fun h => hi (h ▸ j.property)
    exact Function.update_of_ne hji _ _
  simp only [liftReduced_pinned, hc, pinnedEntry_eq_reduced, hx, hy]

theorem parentProjector_twirl_mem {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet) (i : Fin 11) (hi : i ∈ D.val) :
    (∑ u : Trit × Trit, (weylMatrix ζ (singleSiteLabel i u))ᴴ * parentProjector ψ D *
      weylMatrix ζ (singleSiteLabel i u)) = (3 : ℂ) • 1 := by
  classical
  ext x y
  simp only [Matrix.sum_apply]
  rw [local_weyl_twirl hζ]
  have hc : (D.val.erase i).card = 5 := by rw [card_erase_of_mem hi, D.property]
  have hs : (∑ a : Fin 3, parentProjector ψ D (Function.update x i a)
      (Function.update y i a)) = (243 : ℂ) *
        (if ∀ j, j ∉ D.val → x j = y j then pinnedEntry (D.val.erase i) ψ x y else 0) := by
    simp only [parentProjector_eq_liftReduced, Matrix.smul_apply, smul_eq_mul,
      ← mul_sum, liftReduced_trace_mem _ _ _ hi]
  rw [hs, ame_pinned_five hψ _ hc]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hiff : x = y ↔ x i = y i ∧ (∀ j, j ∉ D.val → x j = y j) ∧
      (∀ j ∈ D.val.erase i, x j = y j) := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨hi',hout,hin⟩
      funext j
      by_cases hji : j = i
      · simpa [hji] using hi'
      · by_cases hj : j ∈ D.val
        · exact hin j (mem_erase.mpr ⟨hji,hj⟩)
        · exact hout j hj
  simp only [hiff]
  split_ifs <;> norm_num [hc] <;> tauto

theorem parentProjector_twirl_not_mem {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector 11 3) (D : SixSet) (i : Fin 11) (hi : i ∉ D.val) :
    (∑ u : Trit × Trit, (weylMatrix ζ (singleSiteLabel i u))ᴴ * parentProjector ψ D *
      weylMatrix ζ (singleSiteLabel i u)) = (9 : ℂ) • parentProjector ψ D := by
  classical
  ext x y
  simp only [Matrix.sum_apply]
  rw [local_weyl_twirl hζ]
  by_cases hxy : x i = y i
  · rw [if_pos hxy]
    simp only [parentProjector_eq_liftReduced, Matrix.smul_apply, smul_eq_mul,
      liftReduced_update_not_mem _ _ _ hi _ _ hxy, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [if_neg hxy]
    have hzero : liftReduced D.val ψ x y = 0 := by
      rw [liftReduced_pinned, if_neg (fun h => hxy (h i hi))]
    simp [parentProjector_eq_liftReduced, hzero]

end
end AME113Results.ParentWeylTrials
