import AME113Results.ParentWeylPurity
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-! Nonnegative exact-support Weyl sums of an actual pure state. -/

namespace AME113Results.ParentWeylSupport

open OpenQuantumProblem35 Finset AS ParentWeylPurity
open scoped BigOperators

noncomputable section

def labelSupport {n : ℕ} (v : PauliLabel n) : Finset (Fin n) :=
  univ.filter fun i => v i ≠ 0

theorem extendLabel_support {n : ℕ} (S : Finset (Fin n)) (u : SubLabel S) :
    labelSupport (extendLabel S u) ⊆ S := by
  intro i hi
  by_contra hnot
  have hz := extendLabel_notMem S u hnot
  exact (mem_filter.mp hi).2 hz

theorem extendLabel_restrict {n : ℕ} (S : Finset (Fin n)) (v : PauliLabel n)
    (hv : labelSupport v ⊆ S) : extendLabel S (fun i : S => v i) = v := by
  funext i
  by_cases hi : i ∈ S
  · simp [extendLabel, hi]
  · have hz : v i = 0 := by
      by_contra h
      exact hi (hv (mem_filter.mpr ⟨mem_univ i,h⟩))
    simp [extendLabel, hi, hz]

theorem cumulative_sum {n : ℕ} (S : Finset (Fin n)) (f : PauliLabel n → ℝ) :
    (∑ u : SubLabel S, f (extendLabel S u)) =
      ∑ v : PauliLabel n with labelSupport v ⊆ S, f v := by
  classical
  refine sum_bij (fun u _ => extendLabel S u) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _, extendLabel_support S u⟩
  · intro u _ v _ huv
    funext i
    simpa only [extendLabel_mem] using congrFun huv i
  · intro v hv
    refine ⟨fun i : S => v i, mem_univ _, ?_⟩
    exact extendLabel_restrict S v (mem_filter.mp hv).2
  · intro u _
    rfl

theorem physical_cumulative_parseval {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector n 3) (S : Finset (Fin n)) :
    (∑ v : PauliLabel n with labelSupport v ⊆ S,
      ‖expectation ψ (weylMatrix ζ v)‖^2) = (3 : ℝ)^S.card * purity S ψ := by
  rw [← cumulative_sum]
  exact physical_subsystem_parseval hζ ψ S

/-- Inclusion-exclusion isolates the full support, so the alternating
cumulative sum is nonnegative for every nonnegative collection of weights. -/
theorem exact_support_nonneg {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (support : A → Finset I) (weight : A → ℝ)
    (hw : ∀ a, 0 ≤ weight a) (T : Finset I) :
    0 ≤ ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) *
      ∑ a : A with support a ⊆ U, weight a := by
  classical
  let bad (i : I) : Finset A := univ.filter fun a => i ∉ support a
  let f (a : A) : ℝ := if support a ⊆ T then weight a else 0
  have hf : ∀ a, 0 ≤ f a := by
    intro a
    dsimp [f]
    split_ifs
    · exact hw a
    · exact le_rfl
  have h := inclusion_exclusion_sum_inf_compl T bad f
  have hn : 0 ≤ ∑ U ∈ T.powerset, (-1 : ℤ)^U.card • ∑ a ∈ U.inf bad, f a := by
    rw [← h]
    exact sum_nonneg fun a _ => hf a
  have hinner (U : Finset I) :
      (∑ a ∈ U.inf bad, f a) = ∑ a : A with support a ⊆ T \ U, weight a := by
    have hsets : (U.inf bad).filter (fun a => support a ⊆ T) =
        univ.filter (fun a : A => support a ⊆ T \ U) := by
      ext a
      simp only [mem_filter, mem_inf, bad, mem_univ, true_and]
      constructor
      · rintro ⟨ha,ht⟩ i hi
        exact mem_sdiff.mpr ⟨ht hi, fun hiU => ha i hiU hi⟩
      · intro ha
        refine ⟨?_, fun i hi => (mem_sdiff.mp (ha hi)).1⟩
        intro i hiU hi
        exact (mem_sdiff.mp (ha hi)).2 hiU
    simp only [f, sum_ite, sum_const_zero, add_zero, hsets]
  simp only [hinner, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hn
  have he : (∑ R ∈ T.powerset, (-1 : ℝ)^R.card *
      ∑ a : A with support a ⊆ T \ R, weight a) =
      ∑ U ∈ T.powerset, (-1 : ℝ)^(T.card-U.card) *
        ∑ a : A with support a ⊆ U, weight a := by
    refine sum_bij (fun R _ => T \ R) ?_ ?_ ?_ ?_
    · intro R _
      exact mem_powerset.mpr sdiff_subset
    · intro R hR U hU heq
      have hh := congrArg (fun V => T \ V) heq
      simpa only [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hR),
        Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU)] using hh
    · intro U hU
      exact ⟨T \ U, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powerset.mp hU)⟩
    · intro R hR
      have hr := card_le_card (mem_powerset.mp hR)
      rw [card_sdiff_of_subset (mem_powerset.mp hR), Nat.sub_sub_self hr]
  rw [← he]
  exact hn

def exactWeylPurity {n : ℕ} (ψ : StateVector n 3) (T : Finset (Fin n)) : ℝ :=
  ∑ S ∈ T.powerset, (-1 : ℝ)^(T.card-S.card) * (3 : ℝ)^S.card * purity S ψ

/-- Exact-support Weyl positivity, derived from the physical state. -/
theorem exactWeylPurity_nonneg {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector n 3) (T : Finset (Fin n)) : 0 ≤ exactWeylPurity ψ T := by
  have h := exact_support_nonneg labelSupport
    (fun v : PauliLabel n => ‖expectation ψ (weylMatrix ζ v)‖^2)
    (fun _ => sq_nonneg _) T
  simp_rw [physical_cumulative_parseval hζ ψ, ← mul_assoc] at h
  exact h

end

end AME113Results.ParentWeylSupport
