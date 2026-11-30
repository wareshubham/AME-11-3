import AME113Results.ParentSwapPhysical
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Exact aggregation of physical shadow inequalities by subset cardinality. -/

namespace AME113Results.ParentShadowGrouping

open Finset OpenQuantumProblem35 AS
open scoped BigOperators

noncomputable section

def canonicalSet (t : Fin 12) : Finset (Fin 11) := univ.filter fun i => i.val < t.val

theorem card_canonicalSet : ∀ t : Fin 12, (canonicalSet t).card = t.val := by
  decide +kernel

def cardIndex (S : Finset (Fin 11)) : Fin 12 :=
  ⟨S.card, by have := card_le_card (subset_univ S); simp only [card_univ, Fintype.card_fin] at this; omega⟩

theorem exists_perm_map {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) (h : S.card = T.card) :
    ∃ e : Equiv.Perm I, S.map e.toEmbedding = T := by
  let e : S ≃ T := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, ?_⟩
  ext i
  rw [mem_map_equiv]
  constructor
  · intro hi
    have hx := e.extendSubtype_mem (e.extendSubtype.symm i) hi
    simpa using hx
  · intro hi
    by_contra hn
    have hx := e.extendSubtype_not_mem (e.extendSubtype.symm i) hn
    exact hx (by simpa using hi)

def shadowCoefficient (j : ℕ) (S : Finset (Fin 11)) : ℤ :=
  ∑ J ∈ (univ : Finset (Fin 11)).powersetCard j, (-1 : ℤ) ^ (S ∩ J).card

theorem shadowCoefficient_map (j : ℕ) (S : Finset (Fin 11)) (e : Equiv.Perm (Fin 11)) :
    shadowCoefficient j (S.map e.toEmbedding) = shadowCoefficient j S := by
  unfold shadowCoefficient
  symm
  refine sum_bij (fun J _ => J.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro J hJ
    simpa only [mem_powersetCard, subset_univ, true_and, card_map] using hJ
  · intro J₁ _ J₂ _ hJ
    exact map_injective e.toEmbedding hJ
  · intro J hJ
    refine ⟨J.map e.symm.toEmbedding, ?_, ?_⟩
    · simpa only [mem_powersetCard, subset_univ, true_and, card_map] using hJ
    · ext i
      simp [mem_map_equiv]
  · intro J _
    rw [← map_inter, card_map]

def coeff4 (t : ℕ) : ℤ := ([330,90,-6,-22,-6,10,10,-6,-22,-6,90,330] : List ℤ).getD t 0
def coeff8 (t : ℕ) : ℤ := ([165,-75,21,5,-11,5,5,-11,5,21,-75,165] : List ℤ).getD t 0
def coeff9 (t : ℕ) : ℤ := ([55,-35,19,-7,-1,5,-5,1,7,-19,35,-55] : List ℤ).getD t 0
def coeff10 (t : ℕ) : ℤ := ([11,-9,7,-5,3,-1,-1,3,-5,7,-9,11] : List ℤ).getD t 0

set_option maxRecDepth 8192 in
theorem coefficient_canonical4 : ∀ t : Fin 12,
    shadowCoefficient 4 (canonicalSet t) = coeff4 t.val := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem coefficient_canonical8 : ∀ t : Fin 12,
    shadowCoefficient 8 (canonicalSet t) = coeff8 t.val := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem coefficient_canonical9 : ∀ t : Fin 12,
    shadowCoefficient 9 (canonicalSet t) = coeff9 t.val := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem coefficient_canonical10 : ∀ t : Fin 12,
    shadowCoefficient 10 (canonicalSet t) = coeff10 t.val := by
  decide +kernel

theorem shadowCoefficient_card (j : ℕ) (c : ℕ → ℤ)
    (hc : ∀ t, shadowCoefficient j (canonicalSet t) = c t.val) (S : Finset (Fin 11)) :
    shadowCoefficient j S = c S.card := by
  obtain ⟨e,he⟩ := exists_perm_map S (canonicalSet (cardIndex S))
    (by rw [card_canonicalSet]; rfl)
  rw [← shadowCoefficient_map j S e, he, hc]
  rfl

def shadowValue (v w : Config 11 3 → ℂ) (j : ℕ) : ℝ :=
  ∑ S : Finset (Fin 11), (shadowCoefficient j S : ℝ) * (swapExpectation S v w).re

theorem shadowValue_nonneg (v w : Config 11 3 → ℂ) (j : ℕ) :
    0 ≤ shadowValue v w j := by
  have he : shadowValue v w j =
      ∑ J ∈ (univ : Finset (Fin 11)).powersetCard j,
        (∑ S : Finset (Fin 11), (-1 : ℂ) ^ (S ∩ J).card * swapExpectation S v w).re := by
    unfold shadowValue shadowCoefficient
    simp only [Int.cast_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro J _
    rw [Complex.re_sum]
    apply sum_congr rfl
    intro S _
    have hsign : (-1 : ℂ) ^ (S ∩ J).card =
        Complex.ofReal ((-1 : ℝ) ^ (S ∩ J).card) := by push_cast; rfl
    rw [hsign, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [he]
  exact sum_nonneg fun J _ => ParentSwapPhysical.shadow_sum_nonneg J v w

end

end AME113Results.ParentShadowGrouping
