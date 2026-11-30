import AME113Results.ParentSectorMarginals
import AME113Results.ParentPartialTrace

/-! Coherences between a physical ground sector and its coherent complement. -/

namespace AME113Results.ParentSectorCoherences

open OpenQuantumProblem35 Finset ParentHamiltonianPhysical ParentGroundAlgebra
  ParentSectorAlgebra ParentSectorMarginals ParentMarginalCoordinates ParentPartialTrace AS
open scoped BigOperators Matrix

noncomputable section

def coherentComplement {ψ : StateVector 11 3} (hψ : IsAME ψ) (D : SixSet)
    (j : Sector hψ D) : Config 11 3 → ℂ :=
  (fun x => ψ x) - (sectorVector hψ D j).val

theorem fiveAction_sub (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (A B : Matrix (Config 5 3) (Config 5 3) ℂ) :
    fiveAction ψ π (A - B) = fiveAction ψ π A - fiveAction ψ π B := by
  funext x
  simp [fiveAction, sub_mul, sum_sub_distrib]

theorem coherentComplement_action {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    coherentComplement hψ D j =
      fiveAction ψ (cutPermutation E) (1 - sectorOnCut hψ D j E) := by
  rw [fiveAction_sub, fiveAction_one, sectorOnCut_action]
  rfl

theorem fiveAction_cross_six (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (A B : Matrix (Config 5 3) (Config 5 3) ℂ) (b c : Config 6 3) :
    (∑ a : Config 5 3, fiveAction ψ π A (AME113.splitEquiv π (a,b)) *
      star (fiveAction ψ π B (AME113.splitEquiv π (a,c)))) =
      ∑ d : Config 5 3, ∑ e : Config 5 3,
        (Bᴴ * A) d e * ψ (AME113.splitEquiv π (e,b)) *
          star (ψ (AME113.splitEquiv π (d,c))) := by
  simp only [fiveAction_split, star_sum, star_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_mul]
  apply sum_congr rfl
  intro a _
  ring

theorem crossReduced_six_coordinates (v w : Config 11 3 → ℂ) (E : SixSet)
    (b c : Config 6 3) :
    crossReduced E.val v w (lastConfigEquiv E b) (lastConfigEquiv E c) =
      ∑ a : Config 5 3, v (AME113.splitEquiv (cutPermutation E) (a,b)) *
        star (w (AME113.splitEquiv (cutPermutation E) (a,c))) := by
  simp_rw [split_eq_splice]
  exact ((firstConfigEquiv E).sum_comp
    (fun z => v (splice E.val (lastConfigEquiv E b) z) *
      star (w (splice E.val (lastConfigEquiv E c) z)))).symm

/-- Every six-site trace of the coherence vanishes; the complementary five
sites carry orthogonal readout projections. -/
theorem sector_crossReduced_six_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (j : Sector hψ D) :
    crossReduced E.val (sectorVector hψ D j).val (coherentComplement hψ D j) = 0 := by
  ext b c
  obtain ⟨b,rfl⟩ := (lastConfigEquiv E).surjective b
  obtain ⟨c,rfl⟩ := (lastConfigEquiv E).surjective c
  rw [crossReduced_six_coordinates, coherentComplement_action hψ D E j]
  rw [← sectorOnCut_action hψ D E j, fiveAction_cross_six]
  have hz : (1 - sectorOnCut hψ D j E)ᴴ * sectorOnCut hψ D j E = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      sectorOnCut_hermitian, sub_mul, one_mul, sectorOnCut_idempotent, sub_self]
  simp only [hz, Matrix.zero_apply, zero_mul, sum_const_zero]

/-- Vanishing coherence persists on every subsystem of at most six sites. -/
theorem sector_crossReduced_small_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card ≤ 6) :
    crossReduced S (sectorVector hψ D j).val (coherentComplement hψ D j) = 0 := by
  obtain ⟨T,hST,_hT,hcard⟩ := exists_subsuperset_card_eq
    (subset_univ S) hS (by norm_num : 6 ≤ (univ : Finset (Fin 11)).card)
  exact crossReduced_zero_of_subset hST _ _ (sector_crossReduced_six_zero hψ D ⟨T,hcard⟩ j)

theorem coherent_split_reduced {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card ≤ 6) :
    reduced S ψ = reduced S (sectorVector hψ D j).val +
      reduced S (coherentComplement hψ D j) := by
  have hz := sector_crossReduced_small_zero hψ D j S hS
  have hzr : crossReduced S (coherentComplement hψ D j) (sectorVector hψ D j).val = 0 := by
    rw [← crossReduced_adjoint, hz, Matrix.conjTranspose_zero]
  have hs : (fun x => ψ x) =
      (sectorVector hψ D j).val + coherentComplement hψ D j := by
    simp [coherentComplement]
  calc
    _ = reduced S ((sectorVector hψ D j).val + coherentComplement hψ D j) :=
      congrArg (reduced S) hs
    _ = _ := by rw [reduced_add, hz, hzr, add_zero, add_zero]

/-- On at least five sites the two reductions have orthogonal supports,
as witnessed by their zero Hilbert--Schmidt overlap. -/
theorem coherent_overlap_large_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : 5 ≤ S.card) :
    Matrix.trace (reduced S (sectorVector hψ D j).val *
      reduced S (coherentComplement hψ D j)) = 0 := by
  have hSc : Sᶜ.card ≤ 6 := by
    rw [card_compl]
    simp only [Fintype.card_fin]
    omega
  have hz := sector_crossReduced_small_zero hψ D j Sᶜ hSc
  rw [← swapExpectation_eq_trace, ← compl_compl S, swapExpectation_compl_eq_crossReduced]
  simp [hz]

theorem sector_reduced_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) :
    Matrix.trace (reduced S (sectorVector hψ D j).val) = (sectorRank hψ D j : ℂ) / 243 := by
  rw [reduced_trace]
  simpa only [dotProduct, Pi.star_apply, mul_comm] using sectorVector_norm_sq hψ D j

/-- The coherent split and maximal mixing determine the small-subsystem
cross purities exactly, without a hypothesis about an auxiliary purity word. -/
theorem coherent_overlap_small {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (j : Sector hψ D) (S : Finset (Fin 11)) (hS : S.card ≤ 5) :
    Matrix.trace (reduced S (sectorVector hψ D j).val *
      reduced S (coherentComplement hψ D j)) =
      (1 / 3 : ℂ) ^ S.card * ((sectorRank hψ D j : ℂ) / 243) -
        (purity S (sectorVector hψ D j).val : ℂ) := by
  have hmix := coherent_split_reduced hψ D j S (by omega)
  rw [ame_reduced hψ S hS] at hmix
  have hcomp : reduced S (coherentComplement hψ D j) =
      (1/3 : ℂ)^S.card • 1 - reduced S (sectorVector hψ D j).val := by
    rw [hmix]
    abel
  rw [hcomp, mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub,
    Matrix.trace_smul, sector_reduced_trace, ← purity_eq_trace]
  rfl

end

end AME113Results.ParentSectorCoherences
