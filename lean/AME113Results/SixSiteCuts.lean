import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# The physical six-site cut graph on eleven sites

Vertices are actual six-element subsets of `Fin 11`.  A directed edge consists
of a vertex and its unique shared site.  Reversing the directed edge replaces
the cut by its complement together with that site.  Choosing one direction
from every reversal pair gives the 1,386 unordered physical pairs.
-/

namespace AME113Results.SixSiteCuts

open Finset

abbrev Cut := {B : Finset (Fin 11) // B.card = 6}

theorem card_cut : Fintype.card Cut = 462 := by
  decide +kernel

/-- The unique cut meeting `B` exactly at the specified site `i`. -/
def neighbor (B : Cut) (i : Fin 11) (hi : i ∈ B.val) : Cut :=
  ⟨insert i B.valᶜ, by
    have hn : i ∉ B.valᶜ := by simpa using hi
    rw [card_insert_of_notMem hn, card_compl, B.property]
    decide⟩

@[simp] theorem neighbor_val (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    (neighbor B i hi).val = insert i B.valᶜ := rfl

@[simp] theorem mem_neighbor (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    i ∈ (neighbor B i hi).val := by simp

theorem intersect_neighbor (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    B.val ∩ (neighbor B i hi).val = {i} := by
  ext j
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [h]

theorem neighbor_neighbor (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    neighbor (neighbor B i hi) i (mem_neighbor B i hi) = B := by
  apply Subtype.ext
  ext j
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [h]

theorem neighbor_ne (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    neighbor B i hi ≠ B := by
  intro he
  obtain ⟨j, hj⟩ := exists_ne i
  have hm := congrArg (fun C : Cut => j ∈ C.val) he
  simp only [neighbor_val, mem_insert, mem_compl, hj, false_or] at hm
  exact not_iff_self (Iff.of_eq hm)

theorem neighbor_injective (B : Cut) :
    Function.Injective (fun i : {i : Fin 11 // i ∈ B.val} => neighbor B i.val i.property) := by
  intro i j h
  apply Subtype.ext
  have hi := congrArg (fun C : Cut => B.val ∩ C.val) h
  simpa only [intersect_neighbor, singleton_inj] using hi

/-- Directed physical one-overlap pair, indexed without duplicating a cut. -/
abbrev Dart := {p : Cut × Fin 11 // p.2 ∈ p.1.val}

def dartSigmaEquiv : Dart ≃ (Σ B : Cut, {i : Fin 11 // i ∈ B.val}) where
  toFun d := ⟨d.val.1, ⟨d.val.2, d.property⟩⟩
  invFun d := ⟨(d.1, d.2.val), d.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_dart : Fintype.card Dart = 2772 := by
  rw [Fintype.card_congr dartSigmaEquiv, Fintype.card_sigma]
  have h (B : Cut) : Fintype.card {i : Fin 11 // i ∈ B.val} = 6 := by
    simpa only [Fintype.card_coe] using B.property
  simp only [h, sum_const, card_univ, card_cut, smul_eq_mul]

def reverse (d : Dart) : Dart :=
  ⟨(neighbor d.val.1 d.val.2 d.property, d.val.2),
    mem_neighbor d.val.1 d.val.2 d.property⟩

theorem reverse_reverse (d : Dart) : reverse (reverse d) = d := by
  apply Subtype.ext
  apply Prod.ext
  · exact neighbor_neighbor d.val.1 d.val.2 d.property
  · rfl

theorem reverse_ne (d : Dart) : reverse d ≠ d := by
  intro h
  exact neighbor_ne d.val.1 d.val.2 d.property
    (congrArg (fun e : Dart => e.val.1) h)

noncomputable def dartIndex : Dart ≃ Fin 2772 :=
  Fintype.equivFinOfCardEq card_dart

noncomputable def forward (d : Dart) : Prop := dartIndex d < dartIndex (reverse d)

noncomputable instance : DecidablePred forward := Classical.decPred _

abbrev Edge := {d : Dart // forward d}

theorem forward_reverse {d : Dart} (h : ¬ forward d) : forward (reverse d) := by
  unfold forward at *
  rw [reverse_reverse]
  have hn : dartIndex d ≠ dartIndex (reverse d) := by
    intro he
    exact reverse_ne d (dartIndex.injective he).symm
  exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)

theorem not_forward_reverse {d : Dart} (h : forward d) : ¬ forward (reverse d) := by
  unfold forward at *
  simpa only [reverse_reverse] using not_lt_of_gt h

noncomputable def dartEdgeEquiv : Dart ≃ Edge × Bool where
  toFun d := if h : forward d then (⟨d,h⟩, true)
    else (⟨reverse d, forward_reverse h⟩, false)
  invFun p := if p.2 then p.1.val else reverse p.1.val
  left_inv d := by
    by_cases h : forward d
    · simp [h]
    · simp [h, reverse_reverse]
  right_inv p := by
    rcases p with ⟨e,b⟩
    cases b
    · simp [not_forward_reverse e.property, reverse_reverse]
    · simp [e.property]

theorem card_edge : Fintype.card Edge = 1386 := by
  have h := Fintype.card_congr dartEdgeEquiv
  rw [card_dart, Fintype.card_prod, Fintype.card_bool] at h
  omega

def first (e : Edge) : Cut := e.val.val.1
def second (e : Edge) : Cut := (reverse e.val).val.1
def commonSite (e : Edge) : Fin 11 := e.val.val.2

theorem first_ne_second (e : Edge) : first e ≠ second e := by
  exact Ne.symm (neighbor_ne e.val.val.1 e.val.val.2 e.val.property)

theorem intersection_eq_commonSite (e : Edge) :
    (first e).val ∩ (second e).val = {commonSite e} :=
  intersect_neighbor e.val.val.1 e.val.val.2 e.val.property

def Incident (B : Cut) (e : Edge) : Prop := B = first e ∨ B = second e

noncomputable instance (B : Cut) (e : Edge) : Decidable (Incident B e) :=
  Classical.propDecidable _

/-- Forget the direction of a physical one-overlap pair. -/
noncomputable def edgeOfDart (d : Dart) : Edge := (dartEdgeEquiv d).1

theorem edgeOfDart_forward (e : Edge) : edgeOfDart e.val = e := by
  simp [edgeOfDart, dartEdgeEquiv, e.property]

theorem edgeOfDart_reverse (e : Edge) : edgeOfDart (reverse e.val) = e := by
  simp [edgeOfDart, dartEdgeEquiv, not_forward_reverse e.property, reverse_reverse]

theorem commonSite_edgeOfDart (d : Dart) : commonSite (edgeOfDart d) = d.val.2 := by
  by_cases h : forward d
  · simp [commonSite, edgeOfDart, dartEdgeEquiv, h]
  · simp [commonSite, edgeOfDart, dartEdgeEquiv, h, reverse]

theorem source_incident_edgeOfDart (d : Dart) : Incident d.val.1 (edgeOfDart d) := by
  by_cases h : forward d
  · left
    simp [first, edgeOfDart, dartEdgeEquiv, h]
  · right
    simp [second, edgeOfDart, dartEdgeEquiv, h, reverse_reverse]

theorem commonSite_mem_of_incident {B : Cut} {e : Edge} (h : Incident B e) :
    commonSite e ∈ B.val := by
  rcases h with rfl | rfl
  · exact e.val.property
  · exact mem_neighbor e.val.val.1 e.val.val.2 e.val.property

/-- Every incident edge is determined by its shared site. -/
theorem incident_edgeOfDart {B : Cut} {e : Edge} (h : Incident B e) :
    edgeOfDart ⟨(B, commonSite e), commonSite_mem_of_incident h⟩ = e := by
  rcases h with h | h
  · have hd : (⟨(B, commonSite e), commonSite_mem_of_incident (Or.inl h)⟩ : Dart) =
        e.val := by
      apply Subtype.ext
      apply Prod.ext
      · exact h
      · rfl
    rw [hd, edgeOfDart_forward]
  · have hd : (⟨(B, commonSite e), commonSite_mem_of_incident (Or.inr h)⟩ : Dart) =
        reverse e.val := by
      apply Subtype.ext
      apply Prod.ext
      · exact h
      · rfl
    rw [hd, edgeOfDart_reverse]

noncomputable def siteIncidentEquiv (B : Cut) :
    {i : Fin 11 // i ∈ B.val} ≃ {e : Edge // Incident B e} where
  toFun i := ⟨edgeOfDart ⟨(B, i.val), i.property⟩,
    source_incident_edgeOfDart ⟨(B, i.val), i.property⟩⟩
  invFun e := ⟨commonSite e.val, commonSite_mem_of_incident e.property⟩
  left_inv i := by
    apply Subtype.ext
    exact commonSite_edgeOfDart ⟨(B, i.val), i.property⟩
  right_inv e := by
    apply Subtype.ext
    exact incident_edgeOfDart e.property

theorem incident_degree (B : Cut) :
    (univ.filter fun e : Edge => Incident B e).card = 6 := by
  classical
  have h := Fintype.card_congr (siteIncidentEquiv B)
  simpa [Fintype.card_subtype, B.property] using h.symm

theorem incident_ends (e : Edge) :
    (univ.filter fun B : Cut => Incident B e).card = 2 := by
  classical
  have h : (univ.filter fun B : Cut => Incident B e) = {first e, second e} := by
    ext B
    rw [mem_insert, mem_singleton]
    constructor
    · intro hB
      exact (mem_filter.mp hB).2
    · intro hB
      exact mem_filter.mpr ⟨mem_univ _, hB⟩
  rw [h]
  simp [first_ne_second e]

/-- The neighbor construction covers all pairs of six-sets meeting at one site. -/
theorem eq_neighbor_of_intersection {B C : Cut} {i : Fin 11}
    (h : B.val ∩ C.val = {i}) :
    ∃ hi : i ∈ B.val, C = neighbor B i hi := by
  have hi : i ∈ B.val := (mem_inter.mp (h.symm ▸ mem_singleton_self i)).1
  refine ⟨hi, ?_⟩
  apply Subtype.ext
  apply eq_of_subset_of_card_le
  · intro j hj
    by_cases hjB : j ∈ B.val
    · have hji : j = i := by
        have hm : j ∈ B.val ∩ C.val := mem_inter.mpr ⟨hjB, hj⟩
        simpa only [h, mem_singleton] using hm
      simp [hji]
    · simp [hjB]
  · exact le_of_eq (by rw [C.property, (neighbor B i hi).property])

theorem exists_edge_of_one_overlap {B C : Cut} (h : (B.val ∩ C.val).card = 1) :
    ∃ e : Edge, (first e = B ∧ second e = C) ∨ (first e = C ∧ second e = B) := by
  obtain ⟨i, hi⟩ := card_eq_one.mp h
  obtain ⟨hiB, rfl⟩ := eq_neighbor_of_intersection hi
  let d : Dart := ⟨(B,i), hiB⟩
  refine ⟨edgeOfDart d, ?_⟩
  by_cases hd : forward d
  · left
    simp [edgeOfDart, dartEdgeEquiv, hd, first, second, d, reverse]
  · right
    simp [edgeOfDart, dartEdgeEquiv, hd, first, second, d, reverse, neighbor_neighbor]

/-- Double counting on the actual physical cut graph.  This is the final
combinatorial step once the analytic and code arguments bound exceptional cuts. -/
theorem selected_edge_density (selected : Finset Edge)
    (few_low_degree :
      (univ.filter fun B : Cut => (selected.filter (Incident B)).card < 2).card ≤ 159) :
    303 ≤ selected.card := by
  classical
  have htranspose : (∑ B : Cut, (selected.filter (Incident B)).card) =
      ∑ e ∈ selected, (univ.filter fun B : Cut => Incident B e).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hsum : (∑ B : Cut, (selected.filter (Incident B)).card) =
      2 * selected.card := by
    rw [htranspose]
    simp [incident_ends, Nat.mul_comm]
  have hp (B : Cut) : 2 ≤ (selected.filter (Incident B)).card +
      (if (selected.filter (Incident B)).card < 2 then 2 else 0) := by
    split_ifs <;> omega
  have h := sum_le_sum (s := univ) fun B _ => hp B
  simp only [sum_add_distrib] at h
  rw [hsum] at h
  have hchoose : Nat.choose 11 6 = 462 := by decide
  simp [sum_ite, hchoose] at h
  simp only [Nat.lt_succ_iff] at few_low_degree
  omega

end AME113Results.SixSiteCuts
