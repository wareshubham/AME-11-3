import AME113Results.RankNineBound
import Mathlib.Tactic.Ring

/-! The finite incidence geometry used by the two-logical-qutrit argument. -/

namespace AME113Results.RankNine

open Finset

abbrev Direction := Fin 40
abbrev Group := Fin 40

private def digit (x i : ℕ) : ℕ := x / 3^(3-i) % 3

def directions : Array ℕ := #[1, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53]
def groups : Array (Array Direction) := #[
  #[0, 1, 2, 3],
  #[0, 13, 14, 15],
  #[0, 16, 17, 18],
  #[0, 19, 20, 21],
  #[1, 4, 7, 10],
  #[1, 5, 8, 11],
  #[1, 6, 9, 12],
  #[2, 31, 35, 39],
  #[2, 32, 36, 37],
  #[2, 33, 34, 38],
  #[3, 22, 27, 29],
  #[3, 23, 25, 30],
  #[3, 24, 26, 28],
  #[4, 13, 22, 31],
  #[4, 16, 25, 34],
  #[4, 19, 28, 37],
  #[5, 13, 23, 33],
  #[5, 16, 26, 36],
  #[5, 19, 29, 39],
  #[6, 13, 24, 32],
  #[6, 16, 27, 35],
  #[6, 19, 30, 38],
  #[7, 14, 26, 38],
  #[7, 17, 29, 32],
  #[7, 20, 23, 35],
  #[8, 14, 27, 37],
  #[8, 17, 30, 31],
  #[8, 20, 24, 34],
  #[9, 14, 25, 39],
  #[9, 17, 28, 33],
  #[9, 20, 22, 36],
  #[10, 15, 30, 36],
  #[10, 18, 24, 39],
  #[10, 21, 27, 33],
  #[11, 15, 28, 35],
  #[11, 18, 22, 38],
  #[11, 21, 25, 32],
  #[12, 15, 29, 34],
  #[12, 18, 23, 37],
  #[12, 21, 26, 31]
]

def incident (g : Group) (v : Direction) : Bool := groups[g.val]!.contains v

def commutes (a b : Direction) : Bool :=
  let x := directions[a.val]!
  let y := directions[b.val]!
  (digit x 0 * digit y 2 + digit x 1 * digit y 3 +
    2 * (digit x 2 * digit y 0 + digit x 3 * digit y 1)) % 3 == 0

theorem group_directions_commute : ∀ (g : Group) (u v : Direction),
    incident g u = true → incident g v = true → commutes u v = true := by
  decide +kernel

theorem distinct_commuting_directions_incident : ∀ u v : Direction,
    u ≠ v → commutes u v = true → ∃ g, incident g u = true ∧ incident g v = true := by
  decide +kernel

theorem incidence_degree : ∀ v : Direction,
    ((univ : Finset Group).filter fun g => incident g v = true).card = 4 := by
  decide +kernel

theorem subgroup_degree : ∀ g : Group,
    ((univ : Finset Direction).filter fun v => incident g v = true).card = 4 := by
  decide +kernel

/-- Meeting every maximal commuting logical subgroup requires at least ten labels. -/
theorem ten_le_hitting_set (s : Finset Direction)
    (hs : ∀ g : Group, ∃ v ∈ s, incident g v = true) : 10 ≤ s.card := by
  have hge : (40 : ℕ) ≤ ∑ g : Group, ∑ v ∈ s, if incident g v = true then 1 else 0 := by
    have h : (∑ _ : Group, (1 : ℕ)) ≤
        ∑ g : Group, ∑ v ∈ s, if incident g v = true then 1 else 0 := by
      apply sum_le_sum
      intro g _
      obtain ⟨v,hv,hgv⟩ := hs g
      have hl := single_le_sum
        (f := fun w : Direction => if incident g w = true then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hv
      simpa [hgv] using hl
    simpa using h
  rw [sum_comm] at hge
  have he (v : Direction) : (∑ g : Group, if incident g v = true then (1 : ℕ) else 0) = 4 := by
    rw [← sum_filter]
    simpa using incidence_degree v
  simp only [he, sum_const, nsmul_eq_mul, Nat.cast_id] at hge
  omega

/-- The search branches on the first uncovered subgroup. This adapts
`Ame11_3.TwoQutritWeyl.canHit` to the direction table in this package. -/
private def canHit : ℕ → List Group → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n+1, g :: gs =>
    if (g :: gs).length > 4 * (n+1) then false
    else groups[g.val]!.any fun v => canHit n (gs.filter fun l => !incident l v)

private theorem canHit_of_hits (n : ℕ) (gs : List Group) (s : Finset Direction)
    (hc : s.card ≤ n) (hh : ∀ g ∈ gs, ∃ v ∈ s, incident g v = true)
    (hd : ∀ v, (gs.filter fun g => incident g v).length ≤ 4) :
    canHit n gs = true ∧ gs.length ≤ 4*n := by
  induction n generalizing gs s with
  | zero =>
    cases gs with
    | nil => simp [canHit]
    | cons g gs =>
      obtain ⟨v, hv, _⟩ := hh g (by simp)
      have hs := card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
      simp [hs] at hv
  | succ n ih =>
    cases gs with
    | nil => simp [canHit]
    | cons g gs =>
      obtain ⟨v, hv, hgv⟩ := hh g (by simp)
      let remaining := gs.filter fun l => !incident l v
      have hsub : remaining.Sublist (g :: gs) :=
        List.filter_sublist.trans (List.sublist_cons_self g gs)
      have hrem (l : Group) (hl : l ∈ remaining) : ∃ u ∈ s.erase v, incident l u = true := by
        obtain ⟨hls, hnot⟩ := List.mem_filter.mp hl
        obtain ⟨u, hu, hlu⟩ := hh l (by simp [hls])
        refine ⟨u, mem_erase.mpr ⟨?_, hu⟩, hlu⟩
        rintro rfl
        simp [hlu] at hnot
      have hsize : (s.erase v).card ≤ n := by rw [card_erase_of_mem hv]; omega
      have hdegree (u : Direction) : (remaining.filter fun l => incident l u).length ≤ 4 :=
        ((hsub.filter _).length_le).trans (hd u)
      obtain ⟨hcheck, hlen⟩ := ih remaining (s.erase v) hsize hrem hdegree
      have hpart := List.length_eq_length_filter_add (l := g :: gs) (fun l => incident l v)
      have hpart' : (g :: gs).length = ((g :: gs).filter fun l => incident l v).length +
          remaining.length := by
        simpa [List.filter_cons, hgv, remaining] using hpart
      have hbound : (g :: gs).length ≤ 4*(n+1) := by
        have := hd v
        omega
      refine ⟨?_, hbound⟩
      simp only [canHit, if_neg (Nat.not_lt.mpr hbound), Array.any_eq_true']
      exact ⟨v, Array.contains_iff_mem.mp hgv, hcheck⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- No set of ten directions covers the forty maximal commuting subgroups. -/
theorem eleven_le_hitting_set (s : Finset Direction)
    (hs : ∀ g : Group, ∃ v ∈ s, incident g v = true) : 11 ≤ s.card := by
  have hdegree : ∀ v : Direction, ((List.finRange 40).filter fun g => incident g v).length ≤ 4 := by
    decide +kernel
  have hcheck : canHit 10 (List.finRange 40) = false := by decide +kernel
  by_contra hn
  have hc : s.card ≤ 10 := by omega
  have h := (canHit_of_hits 10 (List.finRange 40) s hc (fun g _ => hs g) hdegree).1
  rw [hcheck] at h
  contradiction

/-- The eleven-direction threshold is attained by a set of directions. -/
theorem eleven_directions_can_hit_all :
    ∃ s : Finset Direction, s.card = 11 ∧ ∀ g : Group, ∃ v ∈ s, incident g v = true := by
  refine ⟨{13, 22, 17, 26, 35, 25, 34, 19, 37, 10, 1}, ?_⟩
  decide +kernel

/-- The rank-nine contradiction at leakage ratio at most `1/274`. -/
theorem purity_contradiction_of_hitting_at_sharper_threshold (p : Direction → ℝ) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/274) (htotal : ∑ v, p v = 4)
    (hhit : ∀ g : Group, ∃ v, incident g v = true ∧ p v ≤ ε^2)
    (hcap : ∀ g : Group, ∑ v with incident g v = true, p v ≤ rankNineSubgroupBound ε)
    (hdephase : ∀ v : Direction,
      ∑ g with incident g v = true, (∑ w with incident g w = true, p w) = 1 + 6*p v) :
    False := by
  classical
  let small := (univ : Finset Direction).filter fun v => p v ≤ ε^2
  have hsmall : 11 ≤ small.card := eleven_le_hitting_set small fun g => by
    obtain ⟨v, hg, hp⟩ := hhit g
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hp⟩, hg⟩
  obtain ⟨s, hss, hcard⟩ := exists_subset_card_eq hsmall
  refine rankNine_purity_contradiction_of_eleven p ε hε₀ hε htotal s hcard ?_ ?_
  · intro v hv
    exact (mem_filter.mp (hss hv)).2
  · intro v
    rw [← hdephase]
    have h := sum_le_sum (s := (univ : Finset Group).filter fun g => incident g v = true)
      (g := fun _ => rankNineSubgroupBound ε) (fun g _ => hcap g)
    simpa only [sum_const, incidence_degree, nsmul_eq_mul, Nat.cast_ofNat] using h

theorem purity_contradiction_of_hitting (p : Direction → ℝ) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/425) (htotal : ∑ v, p v = 4)
    (hhit : ∀ g : Group, ∃ v, incident g v = true ∧ p v ≤ ε^2)
    (hcap : ∀ g : Group, ∑ v with incident g v = true, p v ≤ rankNineSubgroupBound ε)
    (hdephase : ∀ v : Direction,
      ∑ g with incident g v = true, (∑ w with incident g w = true, p w) = 1 + 6*p v) :
    False :=
  purity_contradiction_of_hitting_at_sharper_threshold p ε hε₀
    (hε.trans (by norm_num)) htotal hhit hcap hdephase

/-- Two distinct commuting directions are in exactly one maximal subgroup. -/
theorem joint_incidence_degree : ∀ v w : Direction,
    ((univ : Finset Group).filter fun g => incident g v = true ∧ incident g w = true).card =
      if v = w then 4 else if commutes v w = true then 1 else 0 := by
  decide +kernel

theorem sum_subgroups_through (p : Direction → ℝ) (v : Direction) :
    (∑ g with incident g v = true, ∑ w with incident g w = true, p w) =
      (∑ w with commutes v w = true, p w) + 3*p v := by
  have h : (∑ g with incident g v = true, ∑ w with incident g w = true, p w) =
      ∑ g : Group, ∑ w : Direction, if incident g v = true ∧ incident g w = true then p w else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases hh : incident g v = true
    · simp [hh, sum_filter]
    · simp [hh]
  rw [h, sum_comm, sum_filter]
  have hdecomp : 3*p v = ∑ w : Direction, if v = w then 3*p v else 0 := by
    simp
  rw [hdecomp, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [← sum_filter, sum_const, joint_incidence_degree]
  by_cases he : v = w
  · subst w
    have hself : ∀ u : Direction, commutes u u = true := by decide +kernel
    simp [hself, nsmul_eq_mul]
    ring
  · by_cases hc : commutes v w = true <;> simp [he, hc]

end AME113Results.RankNine
