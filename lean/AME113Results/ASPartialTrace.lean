import AME113.Marginals
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.BigOperators

/-!
# Arbitrary-subsystem partial traces

The definitions in this file use the actual tensor coordinates of a state.
In particular, the AME marginal theorem below is derived from `IsAME`, rather
than supplied as a certificate about an unrelated family of matrices.
-/

namespace AME113Results.AS

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

abbrev ConfigOn (S : Finset I) (d : ℕ) := S → Fin d

/-- Join configurations on a subsystem and its complement. -/
def splice (S : Finset I) (a : ConfigOn S d) (b : ConfigOn Sᶜ d) : I → Fin d :=
  fun i => if hi : i ∈ S then a ⟨i, hi⟩ else b ⟨i, mem_compl.mpr hi⟩

@[simp] theorem splice_mem (S : Finset I) (a : ConfigOn S d) (b : ConfigOn Sᶜ d)
    (i : S) : splice S a b i = a i := by simp [splice, i.property]

@[simp] theorem splice_compl (S : Finset I) (a : ConfigOn S d) (b : ConfigOn Sᶜ d)
    (i : (Sᶜ : Finset I)) : splice S a b i = b i := by
  simp [splice, mem_compl.mp i.property]

/-- Tensor factorization at an arbitrary set of sites. -/
def splitEquiv (S : Finset I) : ConfigOn S d × ConfigOn Sᶜ d ≃ (I → Fin d) where
  toFun p := splice S p.1 p.2
  invFun x := (fun i => x i, fun i => x i)
  left_inv p := by
    rcases p with ⟨a,b⟩
    apply Prod.ext <;> funext i <;> simp
  right_inv x := by
    funext i
    simp only [splice]
    split_ifs <;> rfl

theorem sum_split {R : Type*} [AddCommMonoid R] (S : Finset I)
    (f : (I → Fin d) → R) :
    ∑ x, f x = ∑ a : ConfigOn S d, ∑ b : ConfigOn Sᶜ d, f (splice S a b) := by
  rw [← Fintype.sum_prod_type', ← (splitEquiv S).sum_comp]
  rfl

omit [Fintype I] in
@[simp] theorem card_configOn (S : Finset I) (d : ℕ) :
    Fintype.card (ConfigOn S d) = d ^ S.card := by
  simp [ConfigOn]

/-- A subsystem matrix entry, expressed without choosing an ordering of sites. -/
def reduced (S : Finset I) (ψ : (I → Fin d) → ℂ) :
    Matrix (ConfigOn S d) (ConfigOn S d) ℂ :=
  fun a b => ∑ z : ConfigOn Sᶜ d, ψ (splice S a z) * star (ψ (splice S b z))

/-- Hilbert--Schmidt purity of the actual reduced density matrix. -/
def purity (S : Finset I) (ψ : (I → Fin d) → ℂ) : ℝ :=
  ∑ a, ∑ b, ‖reduced S ψ a b‖ ^ 2

theorem reduced_hermitian (S : Finset I) (ψ : (I → Fin d) → ℂ) :
    (reduced S ψ)ᴴ = reduced S ψ := by
  ext a b
  simp only [Matrix.conjTranspose_apply, reduced, star_sum, star_mul, star_star]

theorem reduced_trace (S : Finset I) (ψ : (I → Fin d) → ℂ) :
    Matrix.trace (reduced S ψ) = ∑ x, ψ x * star (ψ x) := by
  rw [sum_split S]
  rfl

theorem purity_eq_trace (S : Finset I) (ψ : (I → Fin d) → ℂ) :
    (purity S ψ : ℂ) = Matrix.trace (reduced S ψ * reduced S ψ) := by
  unfold purity Matrix.trace
  simp only [Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change ((‖reduced S ψ a b‖ ^ 2 : ℝ) : ℂ) = reduced S ψ a b * reduced S ψ b a
  have hh := congrFun (congrFun (reduced_hermitian S ψ) b) a
  simp only [Matrix.conjTranspose_apply] at hh
  rw [← hh, AME113.mul_star_self_eq]

theorem purity_nonneg (S : Finset I) (ψ : (I → Fin d) → ℂ) : 0 ≤ purity S ψ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- A matrix entry with its subsystem coordinates specified by full configurations. -/
def pinnedEntry (S : Finset I) (ψ : (I → Fin d) → ℂ)
    (x y : I → Fin d) : ℂ :=
  ∑ z, if ∀ i ∈ S, z i = x i then
    ψ z * star (ψ (fun i => if i ∈ S then y i else z i)) else 0

theorem pinnedEntry_eq_reduced (S : Finset I) (ψ : (I → Fin d) → ℂ)
    (x y : I → Fin d) :
    pinnedEntry S ψ x y = reduced S ψ (fun i : S => x i) (fun i : S => y i) := by
  classical
  unfold pinnedEntry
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
  apply congrArg ψ
  funext i
  by_cases hi : i ∈ S <;> simp [splice, hi]

/-- Complex AME marginals on five sites, including the off-diagonal entries. -/
theorem ame_pinned_five {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 11)) (hS : S.card = 5) (x y : Config 11 3) :
    pinnedEntry S ψ x y =
      if (∀ i ∈ S, x i = y i) then (1/3 : ℂ)^S.card else 0 := by
  classical
  by_cases hxy : ∀ i ∈ S, x i = y i
  · rw [if_pos hxy]
    have he : pinnedEntry S ψ x y =
        ((∑ z : Config 11 3, if ∀ i ∈ S, z i = x i then ‖ψ z‖^2 else 0 : ℝ) : ℂ) := by
      unfold pinnedEntry
      rw [Complex.ofReal_sum]
      apply sum_congr rfl
      intro z _
      split_ifs with hz
      · have hm : (fun i => if i ∈ S then y i else z i) = z := by
          funext i
          by_cases hi : i ∈ S
          · simp [hi, ← hxy i hi, hz i hi]
          · simp [hi]
        rw [hm, AME113.mul_star_self_eq]
      · simp
    rw [he, AME113.marginal_eq_of_card_eq_five hψ S hS, hS]
    norm_num
  · rw [if_neg hxy]
    push Not at hxy
    simpa [pinnedEntry] using AME113.offdiag_eq_zero hψ S hS x y hxy

/-- Complex AME marginals on any at most five sites.

The induction traces out one additional physical qutrit at every step.
-/
theorem ame_pinned_aux {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    ∀ k (S : Finset (Fin 11)), S.card + k = 5 → ∀ x y : Config 11 3,
      pinnedEntry S ψ x y =
        if (∀ i ∈ S, x i = y i) then (1/3 : ℂ)^S.card else 0 := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS x y
    exact ame_pinned_five hψ S (by simpa using hS) x y
  | succ k ih =>
    intro S hS x y
    obtain ⟨j,hj⟩ : ∃ j : Fin 11, j ∉ S := by
      by_contra hn
      push Not at hn
      have hu : S = univ := eq_univ_of_forall hn
      simp [hu] at hS
      omega
    have hcard : (insert j S).card = S.card + 1 := card_insert_of_notMem hj
    have hk : (insert j S).card + k = 5 := by omega
    have hsplit : pinnedEntry S ψ x y =
        ∑ c : Fin 3, pinnedEntry (insert j S) ψ
          (Function.update x j c) (Function.update y j c) := by
      unfold pinnedEntry
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      have hiff (c : Fin 3) :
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
        apply congrArg (fun z : Config 11 3 => ψ z)
        funext i
        by_cases hij : i = j
        · subst i
          simp [hj]
        · by_cases hi : i ∈ S <;> simp [hij, hi]
      · rw [if_neg hz]
        simp [hz]
    rw [hsplit]
    simp_rw [ih (insert j S) hk]
    have hiff (c : Fin 3) :
        (∀ i ∈ insert j S, Function.update x j c i = Function.update y j c i) ↔
          ∀ i ∈ S, x i = y i := by
      constructor
      · intro h i hi
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simpa [Function.update_of_ne hij] using h i (mem_insert_of_mem hi)
      · intro h i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          simpa [Function.update_of_ne hij] using h i hi
    simp_rw [hiff]
    by_cases hxy : ∀ i ∈ S, x i = y i
    · simp only [if_pos hxy, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard,
        pow_succ]
      ring
    · simp [hxy]

theorem ame_pinned {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 11)) (hS : S.card ≤ 5) (x y : Config 11 3) :
    pinnedEntry S ψ x y =
      if (∀ i ∈ S, x i = y i) then (1/3 : ℂ)^S.card else 0 :=
  ame_pinned_aux hψ (5-S.card) S (by omega) x y

/-- Every physical AME reduction to at most five sites is the scalar identity. -/
theorem ame_reduced {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 11)) (hS : S.card ≤ 5) :
    reduced S ψ = (1/3 : ℂ)^S.card • 1 := by
  classical
  ext a b
  let z : ConfigOn Sᶜ 3 := fun _ => 0
  have h := ame_pinned hψ S hS (splice S a z) (splice S b z)
  rw [pinnedEntry_eq_reduced] at h
  have ha : (fun i : S => splice S a z i) = a := by funext i; simp
  have hb : (fun i : S => splice S b z i) = b := by funext i; simp
  have he : (∀ i ∈ S, splice S a z i = splice S b z i) ↔ a = b := by
    constructor
    · intro h
      funext i
      simpa using h i i.property
    · rintro rfl
      simp
  simpa [ha, hb, he, Matrix.smul_apply, Matrix.one_apply] using h

end
end AME113Results.AS
