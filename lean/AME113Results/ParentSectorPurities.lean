import AME113Results.ParentSectorCoherences

/-! Actual subsystem purity identities of a physical ground sector. -/

namespace AME113Results.ParentSectorPurities

open OpenQuantumProblem35 Finset ParentHamiltonianPhysical ParentSectorAlgebra
  ParentSectorMarginals ParentMarginalCoordinates ParentPartialTrace ParentSectorCoherences AS
  FiveSitePurity
open scoped BigOperators Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

def doubleComplConfigEquiv (S : Finset I) : ConfigOn Sᶜᶜ d ≃ ConfigOn S d where
  toFun a i := a ⟨i, by simp⟩
  invFun a i := a ⟨i, by simpa using i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem splice_compl_double (S : Finset I) (a : ConfigOn S d) (b : ConfigOn Sᶜ d) :
    splice Sᶜ b ((doubleComplConfigEquiv S).symm a) = splice S a b := by
  funext i
  by_cases hi : i ∈ S <;> simp [splice, hi, doubleComplConfigEquiv]

theorem fiveMarginal_eq_reduced (v : StateVector 11 3) (E : SixSet) (a b : Config 5 3) :
    reduced E.valᶜ v (firstConfigEquiv E a) (firstConfigEquiv E b) =
      fiveMarginal v (cutPermutation E) a b := by
  unfold reduced
  let e := (lastConfigEquiv E).trans (doubleComplConfigEquiv E.val).symm
  rw [← e.sum_comp]
  simp only [e, Equiv.trans_apply, splice_compl_double, ← split_eq_splice]
  rfl

theorem purity_five_coordinates (v : StateVector 11 3) (E : SixSet) :
    purity E.valᶜ v =
      (Matrix.trace (fiveMarginal v (cutPermutation E) *
        fiveMarginal v (cutPermutation E))).re := by
  rw [fiveMarginal_purity_frobenius]
  unfold purity
  rw [← (firstConfigEquiv E).sum_comp]
  apply sum_congr rfl
  intro a _
  rw [← (firstConfigEquiv E).sum_comp]
  simp only [fiveMarginal_eq_reduced]

theorem sector_purity_five_compl {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    purity E.valᶜ (sectorVector hψ D j).val = (sectorRank hψ D j : ℝ) / 59049 := by
  change purity E.valᶜ (mkStateVector (sectorVector hψ D j).val) = _
  rw [purity_five_coordinates, sectorVector_fiveMarginal, Matrix.smul_mul,
    Matrix.mul_smul, sectorOnCut_idempotent, Matrix.trace_smul, Matrix.trace_smul,
    sectorOnCut_trace]
  simp only [smul_eq_mul]
  have h : (1/243 : ℂ) * ((1/243 : ℂ) * (sectorRank hψ D j : ℂ)) =
      ((sectorRank hψ D j : ℝ) / 59049 : ℝ) := by
    push_cast
    ring
  rw [h, Complex.ofReal_re]

theorem sector_purity_five {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card = 5) :
    purity S (sectorVector hψ D j).val = (sectorRank hψ D j : ℝ) / 59049 := by
  let E : SixSet := ⟨Sᶜ, by simp [card_compl, hS]⟩
  have h := sector_purity_five_compl hψ D E j
  simpa only [E, compl_compl] using h

theorem sector_purity_six {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card = 6) :
    purity S (sectorVector hψ D j).val = (sectorRank hψ D j : ℝ) / 59049 := by
  rw [← purity_compl]
  apply sector_purity_five hψ D j Sᶜ
  simp [card_compl, hS]

theorem normalizedSector_purity_five {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card = 5) :
    purity S (normalizedSector hψ D j) = 1 / (sectorRank hψ D j : ℝ) := by
  let E : SixSet := ⟨Sᶜ, by simp [card_compl, hS]⟩
  have h := purity_five_coordinates (normalizedSector hψ D j) E
  rw [normalizedSector_fivePurity] at h
  simpa only [E, compl_compl, Complex.div_natCast_re, Complex.one_re] using h

theorem sector_purity_empty {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    purity ∅ (sectorVector hψ D j).val = ((sectorRank hψ D j : ℝ) / 243)^2 := by
  let : Unique (ConfigOn (∅ : Finset (Fin 11)) 3) := {
    default := fun i => False.elim (notMem_empty i.val i.property)
    uniq a := by funext i; exact False.elim (notMem_empty i.val i.property) }
  have ht := sector_reduced_trace hψ D j ∅
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_unique] at ht
  simp only [purity, Fintype.sum_unique, ht]
  have hc : (sectorRank hψ D j : ℂ) / 243 = ((sectorRank hψ D j : ℝ) / 243 : ℝ) := by
    push_cast
    rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end

end AME113Results.ParentSectorPurities
