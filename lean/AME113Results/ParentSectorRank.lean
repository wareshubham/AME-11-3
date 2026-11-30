import AME113Results.ParentSectorShadowWords

/-! The rank-six lower bound, derived from the physical ground sectors. -/

namespace AME113Results.ParentSectorRank

open OpenQuantumProblem35 Finset AS ParentSectorAlgebra ParentSectorMarginals
  ParentHamiltonianPhysical ParentSectorCoherences ParentSectorShadowWords ParentShadowGrouping
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem inverse_rank_identity (a b c d P Q : ℝ) :
    (4175/21681 : ℝ)*P - Q =
      (3071/14454 : ℝ)*shadowFunctional 9 coeff9 (crossWord a b c d P Q) +
      (65605/1850112 : ℝ)*shadowFunctional 10 coeff10 (selfWord a b c d P Q) +
      (2649/51392 : ℝ)*shadowFunctional 4 coeff4 (selfWord a b c d P Q) +
      (71185/616704 : ℝ)*shadowFunctional 8 coeff8 (selfWord a b c d P Q) +
      (115/693792 : ℝ)*weylFunctional (selfWord a b c d P Q) := by
  norm_num [shadowFunctional, weylFunctional, coeff4, coeff8, coeff9, coeff10,
    selfWord, crossWord, Fin.sum_univ_succ, Nat.choose]
  ring

theorem rank_six_shadow_identity (a b c d P Q : ℝ) :
    (135*shadowFunctional 4 coeff4 (selfWord a b c d P Q) +
      345*shadowFunctional 8 coeff8 (selfWord a b c d P Q) +
      76*shadowFunctional 10 coeff10 (selfWord a b c d P Q))/2 +
      260*shadowFunctional 9 coeff9 (crossWord a b c d P Q) =
        8*(37*P-23*a-144*Q) := by
  norm_num [shadowFunctional, coeff4, coeff8, coeff9, coeff10,
    selfWord, crossWord, Fin.sum_univ_succ, Nat.choose]
  ring

theorem sector_self_shadow_nonneg {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (k : ℕ) (c : ℕ → ℤ)
    (hc : ∀ t : Fin 12, shadowCoefficient k (canonicalSet t) = c t.val) :
    0 ≤ shadowFunctional k c (selfWord
      (selfMean hψ D j 1) (selfMean hψ D j 2) (selfMean hψ D j 3) (selfMean hψ D j 4)
      (((sectorRank hψ D j : ℝ)/243)^2) ((sectorRank hψ D j : ℝ)/59049)) := by
  have h := physical_shadowFunctional_nonneg (sectorVector hψ D j).val
    (sectorVector hψ D j).val k c hc
  simp only [swapExpectation_self, Complex.ofReal_re] at h
  change 0 ≤ shadowFunctional k c (selfMean hψ D j) at h
  rwa [shadowFunctional_congr k c _ _ (selfMean_word hψ D j)] at h

theorem sector_cross_shadow_nonneg {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    0 ≤ shadowFunctional 9 coeff9 (crossWord
      (selfMean hψ D j 1) (selfMean hψ D j 2) (selfMean hψ D j 3) (selfMean hψ D j 4)
      (((sectorRank hψ D j : ℝ)/243)^2) ((sectorRank hψ D j : ℝ)/59049)) := by
  have h := physical_shadowFunctional_nonneg (sectorVector hψ D j).val
    (coherentComplement hψ D j) 9 coeff9 coefficient_canonical9
  change 0 ≤ shadowFunctional 9 coeff9 (crossMean hψ D j) at h
  rwa [shadowFunctional_congr 9 coeff9 _ _ (crossMean_word hψ D j)] at h

theorem sector_weyl_nonneg {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    0 ≤ weylFunctional (selfWord
      (selfMean hψ D j 1) (selfMean hψ D j 2) (selfMean hψ D j 3) (selfMean hψ D j 4)
      (((sectorRank hψ D j : ℝ)/243)^2) ((sectorRank hψ D j : ℝ)/59049)) := by
  have h := physical_weylFunctional_nonneg (mkStateVector (sectorVector hψ D j).val)
  change 0 ≤ weylFunctional (selfMean hψ D j) at h
  rwa [weylFunctional_congr _ _ (selfMean_word hψ D j)] at h

/-- The exact shadow dual certificate applied to the actual sector state. -/
theorem sector_rank_certificate {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) :
    (sectorRank hψ D j : ℝ)/59049 ≤
      (4175/21681 : ℝ)*((sectorRank hψ D j : ℝ)/243)^2 := by
  have h4 := sector_self_shadow_nonneg hψ D j 4 coeff4 coefficient_canonical4
  have h8 := sector_self_shadow_nonneg hψ D j 8 coeff8 coefficient_canonical8
  have h9 := sector_cross_shadow_nonneg hψ D j
  have h10 := sector_self_shadow_nonneg hψ D j 10 coeff10 coefficient_canonical10
  have hW := sector_weyl_nonneg hψ D j
  have hid := inverse_rank_identity
    (selfMean hψ D j 1) (selfMean hψ D j 2) (selfMean hψ D j 3) (selfMean hψ D j 4)
    (((sectorRank hψ D j : ℝ)/243)^2) ((sectorRank hψ D j : ℝ)/59049)
  linarith

/-- Every physical ground sector has at least six flat Schmidt coefficients. -/
theorem sector_rank_at_least_six {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) : 6 ≤ sectorRank hψ D j := by
  have hc := sector_rank_certificate hψ D j
  have hp : (0 : ℝ) < sectorRank hψ D j := by exact_mod_cast sectorRank_pos hψ D j
  by_contra h
  have hs : (sectorRank hψ D j : ℝ) ≤ 5 := by exact_mod_cast (show sectorRank hψ D j ≤ 5 by omega)
  have hm := mul_le_mul_of_nonneg_left hs hp.le
  nlinarith

theorem sector_rank_six_mean_bound {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (hr : sectorRank hψ D j = 6) :
    selfMean hψ D j 1 ≤ (13/23 : ℝ) * ((6:ℝ)/243)^2 := by
  have h4 := sector_self_shadow_nonneg hψ D j 4 coeff4 coefficient_canonical4
  have h8 := sector_self_shadow_nonneg hψ D j 8 coeff8 coefficient_canonical8
  have h9 := sector_cross_shadow_nonneg hψ D j
  have h10 := sector_self_shadow_nonneg hψ D j 10 coeff10 coefficient_canonical10
  have hid := rank_six_shadow_identity
    (selfMean hψ D j 1) (selfMean hψ D j 2) (selfMean hψ D j 3) (selfMean hψ D j 4)
    (((sectorRank hψ D j : ℝ)/243)^2) ((sectorRank hψ D j : ℝ)/59049)
  rw [hr] at h4 h8 h9 h10 hid
  norm_num at h4 h8 h9 h10 hid ⊢
  linarith

end

end AME113Results.ParentSectorRank
