import AME113Results.ParentSectorCoherences
import AME113Results.ParentWeylPurity
import AME113Results.WeylSpectrum
import AME113Results.WeylDephasing

/-! Local transition amplitudes from the source state to its physical sectors. -/

namespace AME113Results.ParentSectorLocalExpectations

open OpenQuantumProblem35 Finset AS ParentSectorAlgebra ParentSectorMarginals
  ParentHamiltonianPhysical ParentSectorCoherences ParentPartialTrace
  ParentMarginalCoordinates ParentWeylPurity
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

variable {n : ℕ}

theorem inner_liftLocal (v w : StateVector n 3) (S : Finset (Fin n))
    (A : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ) :
    ⟪v,matrixAct (liftLocal S A) w⟫_ℂ = Matrix.trace (A*crossReduced S w v) := by
  classical
  rw [← star_dotProduct_eq_state_inner]
  change (∑ x, star (v x) * ∑ y, liftLocal S A x y * w y) = _
  simp_rw [mul_sum]
  rw [sum_split S]
  simp_rw [sum_split S (fun y => star (v _) * (liftLocal S A _ y * w y))]
  simp only [liftLocal_apply_splice]
  calc
    _ = ∑ a : ConfigOn S 3, ∑ b : ConfigOn S 3, A a b *
        ∑ z : ConfigOn Sᶜ 3, w (splice S b z) * star (v (splice S a z)) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      rw [sum_eq_single z]
      · rw [if_pos rfl]
        ring
      · intro t _ ht
        rw [if_neg ht.symm, zero_mul, mul_zero]
      · simp
    _ = _ := rfl

theorem sector_local_source_inner {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card ≤ 6)
    (A : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ) :
    ⟪mkStateVector (sectorVector hψ D j).val,matrixAct (liftLocal S A) ψ⟫_ℂ =
      ⟪mkStateVector (sectorVector hψ D j).val,
        matrixAct (liftLocal S A) (mkStateVector (sectorVector hψ D j).val)⟫_ℂ := by
  have hz := sector_crossReduced_small_zero hψ D j S hS
  have hzr : crossReduced S (coherentComplement hψ D j) (sectorVector hψ D j).val = 0 := by
    rw [← crossReduced_adjoint, hz, Matrix.conjTranspose_zero]
  have hc : ⟪mkStateVector (sectorVector hψ D j).val,
      matrixAct (liftLocal S A) (mkStateVector (coherentComplement hψ D j))⟫_ℂ = 0 := by
    rw [inner_liftLocal]
    change Matrix.trace (A*crossReduced S (coherentComplement hψ D j)
      (sectorVector hψ D j).val) = 0
    rw [hzr, mul_zero, Matrix.trace_zero]
  have hs : ψ = mkStateVector (sectorVector hψ D j).val +
      mkStateVector (coherentComplement hψ D j) := by
    apply PiLp.ext
    intro x
    change ψ x = (sectorVector hψ D j).val x +
      (ψ x-(sectorVector hψ D j).val x)
    ring
  calc
    _ = ⟪mkStateVector (sectorVector hψ D j).val,
        matrixAct (liftLocal S A) (mkStateVector (sectorVector hψ D j).val +
          mkStateVector (coherentComplement hψ D j))⟫_ℂ :=
      congrArg (fun w : StateVector 11 3 =>
        ⟪mkStateVector (sectorVector hψ D j).val,matrixAct (liftLocal S A) w⟫_ℂ) hs
    _ = _ := by rw [matrixAct_add, inner_add_right, hc, add_zero]

theorem sectorScale_ne_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) : sectorScale hψ D j ≠ 0 := by
  have hsq := sectorScale_sq hψ D j
  have hr : (0 : ℝ) < sectorRank hψ D j := by exact_mod_cast sectorRank_pos hψ D j
  have hp : (0 : ℝ) < 243/(sectorRank hψ D j : ℝ) := by positivity
  intro hz
  rw [hz] at hsq
  nlinarith

theorem normalizedSector_local_overlap {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card ≤ 6)
    (A : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ) :
    ⟪normalizedSector hψ D j,matrixAct (liftLocal S A) ψ⟫_ℂ =
      (sectorScale hψ D j : ℂ)⁻¹ * expectation (normalizedSector hψ D j) (liftLocal S A) := by
  have hs : (sectorScale hψ D j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sectorScale_ne_zero hψ D j)
  apply (eq_inv_mul_iff_mul_eq₀ hs).mpr
  unfold normalizedSector
  rw [expectation_inner, matrixAct_smul, inner_smul_left, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, sector_local_source_inner hψ D j S hS]

theorem normalizedSector_local_overlap_norm_sq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card ≤ 6)
    (A : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ) :
    ‖⟪normalizedSector hψ D j,matrixAct (liftLocal S A) ψ⟫_ℂ‖^2 =
      ((sectorRank hψ D j : ℝ)/243) *
        ‖expectation (normalizedSector hψ D j) (liftLocal S A)‖^2 := by
  rw [normalizedSector_local_overlap hψ D j S hS, norm_mul, mul_pow,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, sectorScale_sq,
    inv_div]

/-- The transition amplitudes obey physical subsystem Weyl Parseval, weighted
by the squared norm of the sector component of the source state. -/
theorem sector_local_weyl_parseval {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (S : Finset (Fin 11)) (hS : S.card ≤ 6) :
    (∑ u : SubLabel S,
      ‖⟪normalizedSector hψ D j,matrixAct (weylMatrix ζ (extendLabel S u)) ψ⟫_ℂ‖^2) =
      ((sectorRank hψ D j : ℝ)/243) * (3:ℝ)^S.card *
        purity S (normalizedSector hψ D j) := by
  have hp := physical_subsystem_parseval hζ (normalizedSector hψ D j) S
  simp_rw [weyl_extend_lift] at hp ⊢
  simp_rw [normalizedSector_local_overlap_norm_sq hψ D j S hS]
  rw [← mul_sum, hp]
  ring

end

end AME113Results.ParentSectorLocalExpectations
