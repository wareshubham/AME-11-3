import Mathlib.Tactic

/-! Contraction criterion at the level of consistent marginal tables.
E has 81 rows, B has 243 and the common register C has three.
The physical identification of the contraction as an erased square is external. -/
namespace AME.BalancedContractions
open Finset
open scoped ComplexConjugate

abbrev Q := Fin 3
abbrev Left := Fin 81
abbrev Right := Fin 243

noncomputable def flat {α : Type} [DecidableEq α] (i j : α) : ℂ := if i = j then 1/243 else 0

def tested (X : Left → Left → Q → Q → ℂ) (Y : Right → Right → Q → Q → ℂ) :=
  ∀ e f b d, (∑ u, ∑ v, X e f u v * Y d b v u) =
    if e = f ∧ b = d then (1:ℂ)/243^2 else 0

theorem forward (X : Left → Left → Q → Q → ℂ) (Y : Right → Right → Q → Q → ℂ)
    (hx : ∀ e f u v, X e f u v = flat (e,u) (f,v))
    (hy : ∀ d b, ∑ u, Y d b u u = flat d b) : tested X Y := by
  intro e f b d
  by_cases hef : e = f
  · subst f
    simp only [hx, flat, Prod.mk.injEq, true_and, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, if_true, ← mul_sum, hy]
    by_cases h : b = d
    · subst d
      norm_num [flat]
    · simp [flat, h, Ne.symm h]
  · simp [hx, flat, hef]

private theorem unit_purity (C : Q → Q → ℂ)
    (herm : ∀ u v, C v u = conj (C u v))
    (tr : ∑ u, C u u = 1)
    (pur : ∑ u, ∑ v, C u v * C v u = 1/3) :
    ∀ u v, C u v = if u = v then 1/3 else 0 := by
  let D := fun u v => C u v - if u = v then (1:ℂ)/3 else 0
  have entry (u v : Q) : (Complex.normSq (D u v) : ℂ) =
      C u v * C v u + (if u = v then (-2/3)*C u u + 1/9 else 0) := by
    rw [← Complex.mul_conj, herm u v]
    by_cases h : u = v
    · subst v
      have h3 : conj (3:ℂ) = 3 := by rw [map_ofNat]
      simp [D, ← herm u u, h3]
      ring
    · simp [D, h]
  have hz : ∑ u, ∑ v, Complex.normSq (D u v) = 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, entry, sum_add_distrib, pur, sum_ite_eq, mem_univ,
      if_true, ← mul_sum, tr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.ofReal_zero]
    norm_num
  have hn (u v : Q) : 0 ≤ Complex.normSq (D u v) := Complex.normSq_nonneg _
  have rows := (sum_eq_zero_iff_of_nonneg
    (s := univ) (f := fun u => ∑ v, Complex.normSq (D u v))
    (fun u _ => sum_nonneg fun v _ => hn u v)).mp hz
  intro u v
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => hn u j)).mp (rows u (mem_univ u)) v (mem_univ v)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h)

theorem converse (X : Left → Left → Q → Q → ℂ) (Y : Right → Right → Q → Q → ℂ)
    (C : Q → Q → ℂ) (herm : ∀ u v, C v u = conj (C u v))
    (tr : ∑ u, C u u = 1)
    (hx : ∀ u v, ∑ e, X e e u v = C u v)
    (hy : ∀ u v, ∑ b, Y b b u v = C u v)
    (test : tested X Y) :
    (∀ u v, C u v = if u = v then 1/3 else 0) ∧
    ∀ d b, ∑ u, Y d b u u = flat d b := by
  unfold tested at test
  have reduced (d b : Right) : (∑ u, ∑ v, C u v * Y d b v u) =
      if b = d then (1:ℂ)/729 else 0 := by
    calc
      _ = ∑ e, ∑ u, ∑ v, X e e u v * Y d b v u := by
        rw [sum_comm (s := univ) (t := univ) (f := fun e u => ∑ v, X e e u v * Y d b v u)]
        apply sum_congr rfl
        intro u _
        rw [sum_comm (f := fun e v => X e e u v * Y d b v u)]
        simp only [← sum_mul, hx]
      _ = _ := by
        by_cases h : b = d <;> norm_num [test, h, Left]
  have pur : ∑ u, ∑ v, C u v * C v u = 1/3 := by
    calc
      _ = ∑ b, ∑ u, ∑ v, C u v * Y b b v u := by
        rw [sum_comm (f := fun b u => ∑ v, C u v * Y b b v u)]
        apply sum_congr rfl
        intro u _
        rw [sum_comm (f := fun b v => C u v * Y b b v u)]
        simp only [← mul_sum, hy]
      _ = _ := by norm_num [reduced, Right]
  have hc := unit_purity C herm tr pur
  refine ⟨hc, ?_⟩
  intro d b
  have h := reduced d b
  simp only [hc, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum] at h
  unfold flat
  by_cases he : b = d
  · subst d
    simp only [if_true] at h ⊢
    linear_combination (norm := ring) 3 * h
  · simp only [if_neg he, if_neg (Ne.symm he)] at h ⊢
    linear_combination (norm := ring) 3 * h

#print axioms AME.BalancedContractions.forward
#print axioms AME.BalancedContractions.converse
end AME.BalancedContractions
