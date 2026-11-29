import AME113Results.RankNineBound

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

/-- The numerical rank-nine contradiction from logical dephasing, subgroup
caps and one small direction in each subgroup. -/
theorem purity_contradiction_of_hitting (p : Direction → ℝ) (ε : ℝ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1/425) (htotal : ∑ v, p v = 4)
    (hhit : ∀ g : Group, ∃ v, incident g v = true ∧ p v ≤ ε^2)
    (hcap : ∀ g : Group, ∑ v with incident g v = true, p v ≤ rankNineSubgroupBound ε)
    (hdephase : ∀ v : Direction,
      ∑ g with incident g v = true, (∑ w with incident g w = true, p w) = 1 + 6*p v) :
    False := by
  classical
  let small := (univ : Finset Direction).filter fun v => p v ≤ ε^2
  have hsmall : 10 ≤ small.card := ten_le_hitting_set small fun g => by
    obtain ⟨v, hg, hp⟩ := hhit g
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hp⟩, hg⟩
  obtain ⟨s, hss, hcard⟩ := exists_subset_card_eq hsmall
  refine rankNine_purity_contradiction p ε hε₀ hε htotal s hcard ?_ ?_
  · intro v hv
    exact (mem_filter.mp (hss hv)).2
  · intro v
    rw [← hdephase]
    have h := sum_le_sum (s := (univ : Finset Group).filter fun g => incident g v = true)
      (g := fun _ => rankNineSubgroupBound ε) (fun g _ => hcap g)
    simpa only [sum_const, incidence_degree, nsmul_eq_mul, Nat.cast_ofNat] using h

end AME113Results.RankNine
