import AME113.Marginals
import AME113Results.OverlappingProjectors
import Mathlib.Data.Fintype.EquivFin

namespace AME113Results

open OpenQuantumProblem35 Finset

private def coreSites : Finset (Fin 11) := {0, 1, 2}
def baseSites : Finset (Fin 11) := {0, 1, 2, 3, 4}
def extensionSites : Finset (Fin 11) := {5, 6, 7}

private def remaining (i : Fin 5) : Fin 11 := ⟨i.val + 3, by omega⟩
private def rowIndex : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv

private def baseWord (v : Fin 3 × Fin 3) : Config 11 3 :=
  fun i => if i = 3 then v.1 else if i = 4 then v.2 else 0

private lemma remaining_in_base_or_extension (i : Fin 5) :
    remaining i ∈ baseSites ∨ remaining i ∈ extensionSites := by
  fin_cases i <;> decide

private lemma remaining_not_core (i : Fin 5) : remaining i ∉ coreSites := by
  fin_cases i <;> decide

private lemma remaining_injective : Function.Injective remaining :=
  fun i j h => Fin.ext (by have he := congrArg Fin.val h; change i.val+3 = j.val+3 at he; omega)

private theorem supported_outcome {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (T : Finset (Fin 11)) (hc : T.card = 5) (x : Config 11 3) :
    ∃ y : Config 11 3, ψ y ≠ 0 ∧ ∀ i ∈ T, y i = x i := by
  classical
  by_contra hn
  have hz : ∑ y : Config 11 3, (if ∀ i ∈ T, y i = x i then ‖ψ y‖ ^ 2 else 0) = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases hmatch : ∀ i ∈ T, y i = x i
    · have hy : ψ y = 0 := by
        by_contra h
        exact hn ⟨y, h, hmatch⟩
      simp [hy]
    · simp [hmatch]
  rw [AME113.marginal_eq_of_card_eq_five hψ T hc x] at hz
  norm_num at hz

/-- In a fixed product measurement, the outcomes on sites 5, 6, and 7
cannot all be determined by the outcomes on sites 0 through 4.
Here site indices start at zero. -/
theorem no_three_deterministic_extensions {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (hdet : ∀ x y : Config 11 3, ψ x ≠ 0 → ψ y ≠ 0 →
      (∀ i ∈ baseSites, x i = y i) → ∀ i ∈ extensionSites, x i = y i) : False := by
  classical
  have hp (v : Fin 3 × Fin 3) :=
    supported_outcome hψ baseSites (by decide) (baseWord v)
  choose pick hsup hbase using hp
  let rows : Fin 9 → Fin 5 → Fin 3 := fun i j => pick (rowIndex.symm i) (remaining j)
  apply no_pairwise_uniform_nine_rows rows
  intro i j hij a b
  have hne : remaining i ≠ remaining j := fun h => hij (remaining_injective h)
  let T := insert (remaining i) (insert (remaining j) coreSites)
  have hcardT : T.card = 5 := by
    have hni : remaining i ∉ insert (remaining j) coreSites := by
      simp [hne, remaining_not_core]
    have hn2 : remaining j ∉ coreSites := remaining_not_core j
    show (insert (remaining i) (insert (remaining j) coreSites)).card = 5
    rw [card_insert_of_notMem hni, card_insert_of_notMem hn2, show coreSites.card = 3 by decide]
  let proj : Fin 9 → Fin 3 × Fin 3 := fun r => (rows r i, rows r j)
  have hsurj : Function.Surjective proj := by
    rintro ⟨a', b'⟩
    let target : Config 11 3 := fun k => if k = remaining i then a' else
      if k = remaining j then b' else 0
    obtain ⟨z, hz, htarget⟩ := supported_outcome hψ T hcardT target
    have hcore (k : Fin 11) (hk : k ∈ coreSites) : z k = 0 := by
      rw [htarget k (mem_insert_of_mem (mem_insert_of_mem hk))]
      have hki : k ≠ remaining i := fun h => remaining_not_core i (h ▸ hk)
      have hkj : k ≠ remaining j := fun h => remaining_not_core j (h ▸ hk)
      simp [target, hki, hkj]
    let v := (z 3, z 4)
    have hword (k : Fin 11) (hk : k ∈ baseSites) : baseWord v k = z k := by
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        simpa [baseSites] using hk
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · rw [hcore 0 (by decide)]
        rfl
      · rw [hcore 1 (by decide)]
        rfl
      · rw [hcore 2 (by decide)]
        rfl
      · rfl
      · rfl
    have hagree (k : Fin 11) (hk : k ∈ baseSites) : pick v k = z k :=
      (hbase v k hk).trans (hword k hk)
    have hrows (k : Fin 5) : rows (rowIndex v) k = z (remaining k) := by
      change pick (rowIndex.symm (rowIndex v)) (remaining k) = _
      rw [Equiv.symm_apply_apply]
      rcases remaining_in_base_or_extension k with h | h
      · exact hagree _ h
      · exact hdet _ _ (hsup v) hz hagree _ h
    refine ⟨rowIndex v, Prod.ext ?_ ?_⟩
    · change rows (rowIndex v) i = a'
      rw [hrows i, htarget _ (mem_insert_self _ _)]
      simp [target]
    · change rows (rowIndex v) j = b'
      rw [hrows j, htarget _ (mem_insert_of_mem (mem_insert_self _ _))]
      simp [target, hne.symm]
  have hinj := ((Fintype.bijective_iff_surjective_and_card proj).2 ⟨hsurj, by decide⟩).1
  obtain ⟨r, hr⟩ := hsurj (a,b)
  have hsingle : (univ.filter fun z => rows z i = a ∧ rows z j = b) = {r} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      apply hinj
      exact (Prod.ext h.1 h.2).trans hr.symm
    · intro h
      subst z
      exact ⟨congrArg Prod.fst hr, congrArg Prod.snd hr⟩
  rw [hsingle, card_singleton]

end AME113Results
