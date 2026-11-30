import AME113Results.ComplementaryChoiGram
import AME113Results.ParentOverlapMoment

/-!
# Complementary Choi Grams for physical AME parents

The hypotheses of the complementary qutrit Gram theorem are discharged from
the actual five-site AME marginals, in the same coordinates as the physical
one-overlap parent operators.
-/

namespace AME113Results.ParentChoiGram

open OpenQuantumProblem35 SixSiteCuts ParentHamiltonianPhysical
open ParentOverlapMoment ComplementaryChoiGram SharedSiteTrace Finset
open scoped BigOperators Matrix

noncomputable section

set_option maxRecDepth 8192

@[simp] theorem triple_outer_right (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (a : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3)
    (l : (B.valᶜ : Finset (Fin 11))) :
    tripleEquiv B i hi (a,j,k) l = k l := by
  simp [triple_left]

@[simp] theorem triple_outer_left (B : Cut) (i : Fin 11) (hi : i ∈ B.val)
    (a : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3)
    (l : B.val.erase i) :
    tripleEquiv B i hi (a,j,k) l = j l := by
  have hlB := mem_of_mem_erase l.property
  have hli := ne_of_mem_erase l.property
  simp [triple_left, AS.splice, ParentOverlapMoment.attach, hlB, hli]

theorem traceInput_right_ame {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    traceInput (rightMarginal (tripartiteState ψ B i hi)) = (1/243 : ℂ) • 1 := by
  ext k l
  let x := tripleEquiv B i hi (0, fun _ => 0, k)
  let y := tripleEquiv B i hi (0, fun _ => 0, l)
  have hc (a : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k' : AS.ConfigOn B.valᶜ 3) :
      (∀ q ∈ B.valᶜ, tripleEquiv B i hi (a,j,k') q = x q) ↔ k' = k := by
    constructor
    · intro h
      funext q
      simpa [x] using h q q.property
    · intro hk
      subst k'
      intro q hq
      exact (triple_outer_right B i hi a j k ⟨q,hq⟩).trans
        (triple_outer_right B i hi 0 (fun _ => 0) k ⟨q,hq⟩).symm
  have hr (a : Fin 3) (j : AS.ConfigOn (B.val.erase i) 3) (k' : AS.ConfigOn B.valᶜ 3) :
      (fun q => if q ∈ B.valᶜ then y q else tripleEquiv B i hi (a,j,k') q) =
        tripleEquiv B i hi (a,j,l) := by
    funext q
    by_cases hq : q ∈ B.val
    · simp [triple_left, AS.splice, hq]
    · simp [y, triple_left, AS.splice, hq]
  have he : (∀ q ∈ B.valᶜ, x q = y q) ↔ k = l := by
    constructor
    · intro h
      funext q
      simpa [x,y] using h q q.property
    · rintro rfl
      simp [x,y]
  have h := AS.ame_pinned hψ B.valᶜ (by rw [complement_card B]) x y
  unfold AS.pinnedEntry at h
  rw [← (tripleEquiv B i hi).sum_comp] at h
  simp only [Fintype.sum_prod_type] at h
  simp_rw [hc, hr] at h
  simp only [sum_ite_eq', mem_univ, if_true, he, complement_card] at h
  norm_num only [one_div, inv_pow, Nat.reducePow] at h
  simpa only [traceInput, rightMarginal, tripartiteState, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, one_div] using h

theorem traceInput_left_ame {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    traceInput (leftMarginal (tripartiteState ψ B i hi)) = (1/243 : ℂ) • 1 := by
  ext j l
  let x := tripleEquiv B i hi (0, j, fun _ => 0)
  let y := tripleEquiv B i hi (0, l, fun _ => 0)
  have hc (a : Fin 3) (j' : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3) :
      (∀ q ∈ B.val.erase i, tripleEquiv B i hi (a,j',k) q = x q) ↔ j' = j := by
    constructor
    · intro h
      funext q
      simpa [x] using h q q.property
    · intro hj
      subst j'
      intro q hq
      exact (triple_outer_left B i hi a j k ⟨q,hq⟩).trans
        (triple_outer_left B i hi 0 j (fun _ => 0) ⟨q,hq⟩).symm
  have hr (a : Fin 3) (j' : AS.ConfigOn (B.val.erase i) 3) (k : AS.ConfigOn B.valᶜ 3) :
      (fun q => if q ∈ B.val.erase i then y q else tripleEquiv B i hi (a,j',k) q) =
        tripleEquiv B i hi (a,l,k) := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp
    · by_cases hq : q ∈ B.val
      · simp [y, triple_left, AS.splice, ParentOverlapMoment.attach, hq, hqi]
      · simp [triple_left, AS.splice, hq]
  have he : (∀ q ∈ B.val.erase i, x q = y q) ↔ j = l := by
    constructor
    · intro h
      funext q
      simpa [x,y] using h q q.property
    · rintro rfl
      simp [x,y]
  have hcard : (B.val.erase i).card = 5 := by
    rw [card_erase_of_mem hi, B.property]
  have h := AS.ame_pinned hψ (B.val.erase i) (by rw [hcard]) x y
  unfold AS.pinnedEntry at h
  rw [← (tripleEquiv B i hi).sum_comp] at h
  simp only [Fintype.sum_prod_type] at h
  simp_rw [hc, hr] at h
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, he, hcard] at h
  norm_num only [one_div, inv_pow, Nat.reducePow] at h
  simpa only [traceInput, leftMarginal, tripartiteState, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, one_div] using h

/-- Equality of the two complementary Choi Grams is a theorem of the actual
AME amplitudes, with no Gram-equality hypothesis. -/
theorem parent_complementary_gram {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    gram (leftMarginal (tripartiteState ψ B i hi)) =
      gram (rightMarginal (tripartiteState ψ B i hi)) :=
  balanced_complementary_gram _ (1/243) (traceInput_left_ame hψ B i hi)
    (traceInput_right_ame hψ B i hi)

end
end AME113Results.ParentChoiGram
