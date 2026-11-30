import AME113Results.ASMixedSwap
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Partial trace identities used for physical ground-sector coherences. -/

namespace AME113Results.ParentPartialTrace

open Finset AS
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

def crossPinned (S : Finset I) (v w : (I → Fin d) → ℂ) (x y : I → Fin d) : ℂ :=
  ∑ z, if ∀ i ∈ S, z i = x i then
    v z * star (w (fun i => if i ∈ S then y i else z i)) else 0

theorem crossPinned_eq (S : Finset I) (v w : (I → Fin d) → ℂ) (x y : I → Fin d) :
    crossPinned S v w x y = crossReduced S v w (fun i : S => x i) (fun i : S => y i) := by
  classical
  unfold crossPinned
  rw [sum_split S, sum_comm]
  have hiff (a : ConfigOn S d) (z : ConfigOn Sᶜ d) :
      (∀ i ∈ S, splice S a z i = x i) ↔ a = fun i : S => x i := by
    constructor
    · intro h
      funext i
      simpa using h i i.property
    · rintro rfl i hi
      simpa using splice_mem S (fun i => x i) z ⟨i,hi⟩
  simp_rw [hiff]
  simp only [sum_ite_eq', mem_univ, if_true]
  apply sum_congr rfl
  intro z _
  congr 2
  apply congrArg w
  funext i
  by_cases hi : i ∈ S <;> simp [splice, hi]

theorem crossPinned_insert_trace (S : Finset I) {j : I} (hj : j ∉ S)
    (v w : (I → Fin d) → ℂ) (x y : I → Fin d) :
    crossPinned S v w x y = ∑ c : Fin d, crossPinned (insert j S) v w
      (Function.update x j c) (Function.update y j c) := by
  unfold crossPinned
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have hiff (c : Fin d) :
      (∀ i ∈ insert j S, z i = Function.update x j c i) ↔
        z j = c ∧ ∀ i ∈ S, z i = x i := by
    constructor
    · intro h
      refine ⟨by simpa using h j (mem_insert_self _ _), fun i hi => ?_⟩
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simpa [Function.update_of_ne hij] using h i (mem_insert_of_mem hi)
    · rintro ⟨hc,hs⟩ i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using hc
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simpa [Function.update_of_ne hij] using hs i hi
  simp_rw [hiff]
  by_cases hz : ∀ i ∈ S, z i = x i
  · rw [if_pos hz]
    simp only [and_iff_left hz]
    rw [sum_ite_eq, if_pos (mem_univ _)]
    congr 2
    apply congrArg w
    funext i
    by_cases hij : i = j
    · subst i
      simp [hj]
    · by_cases hi : i ∈ S <;> simp [hij, hi]
  · rw [if_neg hz]
    simp [hz]

/-- Tracing out additional sites preserves a vanishing cross operator. -/
theorem crossPinned_zero_of_subset {S T : Finset I} (hST : S ⊆ T)
    (v w : (I → Fin d) → ℂ) (hT : ∀ x y, crossPinned T v w x y = 0) :
    ∀ x y, crossPinned S v w x y = 0 := by
  have H : ∀ k (S : Finset I), S ⊆ T → T.card = S.card + k →
      ∀ x y, crossPinned S v w x y = 0 := by
    intro k
    induction k with
    | zero =>
      intro S hST hc x y
      have hEq : S = T := eq_of_subset_of_card_le hST (by omega)
      simpa [hEq] using hT x y
    | succ k ih =>
      intro S hST hc x y
      have hTS : ¬ T ⊆ S := by
        intro ht
        have hcard := card_le_card ht
        omega
      obtain ⟨j,hjT,hjS⟩ := not_subset.mp hTS
      rw [crossPinned_insert_trace S hjS]
      apply sum_eq_zero
      intro c _
      apply ih (insert j S) (insert_subset hjT hST)
      rw [card_insert_of_notMem hjS]
      omega
  exact H (T.card - S.card) S hST (by have := card_le_card hST; omega)

theorem crossReduced_zero_of_subset [NeZero d] {S T : Finset I} (hST : S ⊆ T)
    (v w : (I → Fin d) → ℂ) (hT : crossReduced T v w = 0) :
    crossReduced S v w = 0 := by
  classical
  let z : ConfigOn Sᶜ d := fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  ext a b
  have ht : ∀ x y, crossPinned T v w x y = 0 := by
    intro x y
    rw [crossPinned_eq, hT]
    rfl
  have h := crossPinned_zero_of_subset hST v w ht (splice S a z) (splice S b z)
  simpa [crossPinned_eq] using h

theorem crossReduced_adjoint (S : Finset I) (v w : (I → Fin d) → ℂ) :
    (crossReduced S v w)ᴴ = crossReduced S w v := by
  ext a b
  simp only [Matrix.conjTranspose_apply, crossReduced, star_sum, star_mul, star_star]

theorem reduced_add (S : Finset I) (v w : (I → Fin d) → ℂ) :
    reduced S (v + w) = reduced S v + reduced S w +
      crossReduced S v w + crossReduced S w v := by
  ext a b
  simp only [reduced, crossReduced, Pi.add_apply, star_add, Matrix.add_apply,
    add_mul, mul_add, sum_add_distrib]
  ring

theorem reduced_smul (S : Finset I) (v : (I → Fin d) → ℂ) (c : ℂ) :
    reduced S (c • v) = (c * star c) • reduced S v := by
  ext a b
  simp only [reduced, Pi.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply, mul_sum]
  apply sum_congr rfl
  intro z _
  ring

theorem reduced_posSemidef (S : Finset I) (v : (I → Fin d) → ℂ) :
    Matrix.PosSemidef (reduced S v) := by
  let M : Matrix (ConfigOn S d) (ConfigOn Sᶜ d) ℂ := fun a z => v (splice S a z)
  have h : reduced S v = M * Mᴴ := by
    ext a b
    rfl
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose M

theorem purity_smul (S : Finset I) (v : (I → Fin d) → ℂ) (c : ℂ) :
    purity S (c • v) = ‖c‖^4 * purity S v := by
  unfold purity
  rw [reduced_smul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∑ a, ‖c‖^4 * ∑ b, ‖reduced S v a b‖^2 := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      rw [norm_mul, norm_mul, norm_star]
      ring
    _ = _ := (mul_sum _ _ _).symm

end

end AME113Results.ParentPartialTrace
