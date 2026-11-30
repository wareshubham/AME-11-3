import AME113Results.ParentSectorPurities
import AME113Results.ParentShadowGrouping
import AME113Results.ParentCardinalAverages
import AME113Results.ParentWeylSupport
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Physical self/cross purity words and their shadow and Weyl inequalities. -/

namespace AME113Results.ParentSectorShadowWords

open OpenQuantumProblem35 Finset AS ParentSectorAlgebra ParentSectorMarginals
  ParentHamiltonianPhysical ParentSectorCoherences ParentSectorPurities
  ParentShadowGrouping ParentCardinalAverages ParentWeylSupport
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def shadowFunctional (j : ℕ) (c : ℕ → ℤ) (u : ℕ → ℝ) : ℝ :=
  (∑ t : Fin 12, (c t.val : ℝ) * ((11 : ℕ).choose t.val : ℝ) * u t.val) /
    ((11 : ℕ).choose j : ℝ)

theorem physical_shadowFunctional_nonneg (v w : Config 11 3 → ℂ) (j : ℕ)
    (c : ℕ → ℤ) (hc : ∀ t : Fin 12, shadowCoefficient j (canonicalSet t) = c t.val) :
    0 ≤ shadowFunctional j c (layerMean (fun S => (swapExpectation S v w).re)) := by
  have hv : shadowValue v w j = ∑ t : Fin 12,
      (c t.val : ℝ) * ((11 : ℕ).choose t.val : ℝ) *
        layerMean (fun S => (swapExpectation S v w).re) t.val := by
    unfold shadowValue
    simp_rw [shadowCoefficient_card j c hc]
    exact weighted_mean_sum (fun k => (c k : ℝ)) _
  unfold shadowFunctional
  rw [← hv]
  exact div_nonneg (shadowValue_nonneg v w j) (Nat.cast_nonneg _)

def weylFunctional (u : ℕ → ℝ) : ℝ :=
  ∑ t : Fin 9, (-1 : ℝ)^(8-t.val) * ((8 : ℕ).choose t.val : ℝ) * 3^t.val * u t.val

theorem shadowFunctional_congr (j : ℕ) (c : ℕ → ℤ) (u v : ℕ → ℝ)
    (h : ∀ t : Fin 12, u t.val = v t.val) :
    shadowFunctional j c u = shadowFunctional j c v := by
  unfold shadowFunctional
  congr 1
  apply sum_congr rfl
  intro t _
  rw [h t]

theorem weylFunctional_congr (u v : ℕ → ℝ)
    (h : ∀ t : Fin 12, u t.val = v t.val) :
    weylFunctional u = weylFunctional v := by
  unfold weylFunctional
  apply sum_congr rfl
  intro t _
  rw [h ⟨t.val, by omega⟩]

theorem physical_weylFunctional_nonneg (v : StateVector 11 3) :
    0 ≤ weylFunctional (layerMean (fun S => purity S v)) := by
  have hp (T : Sites) : 0 ≤ exactWeylPurity v T :=
    exactWeylPurity_nonneg (Complex.isPrimitiveRoot_exp 3 (by decide)) v T
  have hsum := sum_nonneg (s := (univ : Sites).powersetCard 8) fun T _ => hp T
  have he : (∑ T ∈ (univ : Sites).powersetCard 8, exactWeylPurity v T) =
      165 * weylFunctional (layerMean (fun S => purity S v)) := by
    calc
      _ = ∑ T ∈ (univ : Sites).powersetCard 8,
          ∑ S ∈ T.powerset, (-1 : ℝ)^(8-S.card) * 3^S.card * purity S v := by
        apply sum_congr rfl
        intro T hT
        unfold exactWeylPurity
        rw [(mem_powersetCard.mp hT).2]
      _ = ∑ S : Sites,
          (if S.card ≤ 8 then ((11-S.card).choose (8-S.card) : ℝ) else 0) *
            ((-1 : ℝ)^(8-S.card) * 3^S.card * purity S v) :=
        sum_powersets_in_layer 8 _
      _ = ∑ S : Sites,
          ((if S.card ≤ 8 then ((11-S.card).choose (8-S.card) : ℝ) else 0) *
            (-1 : ℝ)^(8-S.card) * 3^S.card) * purity S v := by
        apply sum_congr rfl
        intro S _
        ring
      _ = _ := by
        rw [weighted_mean_sum
          (fun k => (if k ≤ 8 then ((11-k).choose (8-k) : ℝ) else 0) *
            (-1 : ℝ)^(8-k) * 3^k) (fun S => purity S v)]
        norm_num [weylFunctional, Fin.sum_univ_succ, Nat.choose]
        ring
  rw [he] at hsum
  linarith

def selfMean {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) : ℕ → ℝ := layerMean (fun S => purity S (sectorVector hψ D j).val)

def crossMean {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) : ℕ → ℝ :=
  layerMean (fun S => (swapExpectation S (sectorVector hψ D j).val
    (coherentComplement hψ D j)).re)

theorem selfMean_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    selfMean hψ D j 0 = ((sectorRank hψ D j : ℝ)/243)^2 := by
  simp only [selfMean, layerMean, powersetCard_zero, sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, div_one, sector_purity_empty]

theorem selfMean_five {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    selfMean hψ D j 5 = (sectorRank hψ D j : ℝ)/59049 := by
  change layerMean _ 5 = _
  rw [layerMean_congr _ (fun _ => (sectorRank hψ D j : ℝ)/59049)
    (fun S hS => sector_purity_five hψ D j S hS), layerMean_const (by decide)]

theorem selfMean_six {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    selfMean hψ D j 6 = (sectorRank hψ D j : ℝ)/59049 := by
  change layerMean _ 6 = _
  rw [layerMean_congr _ (fun _ => (sectorRank hψ D j : ℝ)/59049)
    (fun S hS => sector_purity_six hψ D j S hS), layerMean_const (by decide)]

theorem selfMean_compl {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) {k : ℕ} (hk : k ≤ 11) :
    selfMean hψ D j (11-k) = selfMean hψ D j k :=
  layerMean_compl hk _ (fun S => purity_compl S _)

theorem crossMean_small {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) {k : ℕ} (hk : k ≤ 4) :
    crossMean hψ D j k = (1/3 : ℝ)^k * ((sectorRank hψ D j : ℝ)/243) -
      selfMean hψ D j k := by
  have hpoint (S : Sites) (hS : S.card = k) :
      (swapExpectation S (sectorVector hψ D j).val (coherentComplement hψ D j)).re =
        (1/3 : ℝ)^k * ((sectorRank hψ D j : ℝ)/243) - purity S (sectorVector hψ D j).val := by
    rw [swapExpectation_eq_trace, coherent_overlap_small hψ D j S (by omega), hS]
    have hc : (1/3 : ℂ)^k * ((sectorRank hψ D j : ℂ)/243) -
        (purity S (sectorVector hψ D j).val : ℂ) =
        Complex.ofReal ((1/3 : ℝ)^k * ((sectorRank hψ D j : ℝ)/243) -
          purity S (sectorVector hψ D j).val) := by
      push_cast
      rfl
    rw [hc, Complex.ofReal_re]
  unfold crossMean
  rw [layerMean_congr _ _ hpoint, layerMean_sub, layerMean_const (by omega)]
  rfl

theorem crossMean_large {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) {k : ℕ} (hk : 5 ≤ k) :
    crossMean hψ D j k = 0 := by
  unfold crossMean layerMean
  have hz : (∑ S ∈ (univ : Sites).powersetCard k,
      (swapExpectation S (sectorVector hψ D j).val (coherentComplement hψ D j)).re) = 0 := by
    apply sum_eq_zero
    intro S hS
    rw [swapExpectation_eq_trace,
      coherent_overlap_large_zero hψ D j S (by have := (mem_powersetCard.mp hS).2; omega)]
    rfl
  rw [hz, zero_div]

def selfWord (a b c d P Q : ℝ) (k : ℕ) : ℝ :=
  [P,a,b,c,d,Q,Q,d,c,b,a,P].getD k 0

def crossWord (a b c d P Q : ℝ) (k : ℕ) : ℝ :=
  [243*Q-P,81*Q-a,27*Q-b,9*Q-c,3*Q-d,0,0,0,0,0,0,0].getD k 0

theorem selfMean_word {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (t : Fin 12) :
    selfMean hψ D j t.val = selfWord
      (selfMean hψ D j 1) (selfMean hψ D j 2) (selfMean hψ D j 3) (selfMean hψ D j 4)
      (((sectorRank hψ D j : ℝ)/243)^2) ((sectorRank hψ D j : ℝ)/59049) t.val := by
  fin_cases t
  · change selfMean hψ D j 0 = ((sectorRank hψ D j : ℝ)/243)^2
    exact selfMean_zero hψ D j
  · rfl
  · rfl
  · rfl
  · rfl
  · change selfMean hψ D j 5 = (sectorRank hψ D j : ℝ)/59049
    exact selfMean_five hψ D j
  · change selfMean hψ D j 6 = (sectorRank hψ D j : ℝ)/59049
    exact selfMean_six hψ D j
  · change selfMean hψ D j 7 = selfMean hψ D j 4
    have h := selfMean_compl hψ D j (by decide : 4 ≤ 11)
    norm_num only [Nat.reduceSub] at h
    exact h
  · change selfMean hψ D j 8 = selfMean hψ D j 3
    have h := selfMean_compl hψ D j (by decide : 3 ≤ 11)
    norm_num only [Nat.reduceSub] at h
    exact h
  · change selfMean hψ D j 9 = selfMean hψ D j 2
    have h := selfMean_compl hψ D j (by decide : 2 ≤ 11)
    norm_num only [Nat.reduceSub] at h
    exact h
  · change selfMean hψ D j 10 = selfMean hψ D j 1
    have h := selfMean_compl hψ D j (by decide : 1 ≤ 11)
    norm_num only [Nat.reduceSub] at h
    exact h
  · change selfMean hψ D j 11 = ((sectorRank hψ D j : ℝ)/243)^2
    have h := selfMean_compl hψ D j (by decide : 0 ≤ 11)
    norm_num only [Nat.reduceSub] at h
    exact h.trans (selfMean_zero hψ D j)

theorem crossMean_word {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (t : Fin 12) :
    crossMean hψ D j t.val = crossWord
      (selfMean hψ D j 1) (selfMean hψ D j 2) (selfMean hψ D j 3) (selfMean hψ D j 4)
      (((sectorRank hψ D j : ℝ)/243)^2) ((sectorRank hψ D j : ℝ)/59049) t.val := by
  fin_cases t
  · change crossMean hψ D j 0 = 243*((sectorRank hψ D j : ℝ)/59049) -
      ((sectorRank hψ D j : ℝ)/243)^2
    rw [crossMean_small hψ D j (by decide), selfMean_zero]
    ring
  · change crossMean hψ D j 1 = 81*((sectorRank hψ D j : ℝ)/59049) - selfMean hψ D j 1
    rw [crossMean_small hψ D j (by decide)]
    ring
  · change crossMean hψ D j 2 = 27*((sectorRank hψ D j : ℝ)/59049) - selfMean hψ D j 2
    rw [crossMean_small hψ D j (by decide)]
    ring
  · change crossMean hψ D j 3 = 9*((sectorRank hψ D j : ℝ)/59049) - selfMean hψ D j 3
    rw [crossMean_small hψ D j (by decide)]
    ring
  · change crossMean hψ D j 4 = 3*((sectorRank hψ D j : ℝ)/59049) - selfMean hψ D j 4
    rw [crossMean_small hψ D j (by decide)]
    ring
  all_goals change crossMean hψ D j _ = 0
  all_goals exact crossMean_large hψ D j (by decide)

end

end AME113Results.ParentSectorShadowWords
