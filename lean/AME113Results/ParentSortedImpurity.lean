import AME113Results.ParentPositiveGap
import Mathlib.Data.Fin.Tuple.Sort

/-! Sorting the physical one-site rates for the strict eleven-site optimization. -/

namespace AME113Results.ParentSortedImpurity

open Finset
open scoped BigOperators

noncomputable section

/-- The strict impurity bound in site-indexed form.  Every five-site miss
constraint is retained, so no ordering assumption on the physical sites is needed. -/
theorem strict_impurity_of_subsets (q I : Fin 11 → ℝ)
    (hq : ∀ i, 0 ≤ q i)
    (hfive : ∀ S : Finset (Fin 11), S.card = 5 → (6/7 : ℝ) ≤ ∑ i ∈ S, q i)
    (htotal : (20/7 : ℝ) ≤ ∑ i, q i)
    (hlinear : ∀ i, q i ≤ I i)
    (hquad : ∀ i, 2*q i*(1-q i) ≤ I i) :
    (922/245 : ℝ) < ∑ i, I i := by
  classical
  let σ := Tuple.sort q
  let a : Fin 4 → ℝ := fun i => q (σ (Fin.castAdd 7 i))
  let b : Fin 7 → ℝ := fun i => q (σ (Fin.natAdd 4 i))
  let A : Fin 4 → ℝ := fun i => I (σ (Fin.castAdd 7 i))
  let B : Fin 7 → ℝ := fun i => I (σ (Fin.natAdd 4 i))
  let s : ℝ := q (σ ⟨4, by decide⟩)
  have hsort : Monotone (fun i => q (σ i)) := Tuple.monotone_sort q
  have ha0 (i : Fin 4) : 0 ≤ a i := hq _
  have has (i : Fin 4) : a i ≤ s := by
    apply hsort
    change i.val ≤ 4
    omega
  have hsb (i : Fin 7) : s ≤ b i := by
    apply hsort
    change 4 ≤ 4+i.val
    omega
  let e : Fin 5 ↪ Fin 11 := {
    toFun := fun i => σ ⟨i.val, by omega⟩
    inj' := by
      intro i j h
      have hv := congrArg Fin.val (σ.injective h)
      exact Fin.ext hv
  }
  let S : Finset (Fin 11) := univ.map e
  have hScard : S.card = 5 := by simp [S]
  have hfirst := hfive S hScard
  have hfirstsum : (∑ i ∈ S, q i) = (∑ i, a i) + s := by
    simp only [S, sum_map]
    change (∑ k : Fin 5, q (σ ⟨k.val, by omega⟩)) = (∑ i, a i) + s
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hfirstsum] at hfirst
  have htot : (20/7 : ℝ) ≤ (∑ i, a i) + ∑ i, b i := by
    have he : (∑ i, a i) + ∑ i, b i = ∑ i : Fin 11, q i := by
      rw [← Fin.sum_univ_add (fun i : Fin (4+7) => q (σ i))]
      exact Equiv.sum_comp σ q
    rw [he]
    exact htotal
  have h := ParentPositiveGap.strict_impurity_bound a A b B s ha0 has hsb hfirst htot
    (fun i => hlinear _) (fun i => hquad _) (fun i => hlinear _) (fun i => hquad _)
  have he : (∑ i, A i) + ∑ i, B i = ∑ i : Fin 11, I i := by
    rw [← Fin.sum_univ_add (fun i : Fin (4+7) => I (σ i))]
    exact Equiv.sum_comp σ I
  rwa [he] at h

end

end AME113Results.ParentSortedImpurity
