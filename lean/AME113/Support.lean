import AME113.MaxModulus

/-!
# The support of an AME(11,3) state

Let `N` be the number of nonzero amplitudes of an $\mathrm{AME}(11,3)$ state `ψ`. By `le_ncard_support`,
`N ≥ 729`.

* `ncard_support_eq_or_ge` : `N = 729` or `N ≥ 735`.
* `five_le_hammingDist_of_ncard_eq` : if `N = 729`, then any two distinct configurations of the support
  are at Hamming distance at least `5`, so the support is a perfect code of length `11`, size `3 ^ 6`
  and minimum distance `5`.

*Proof that `N ∉ [730, 734]`.* Write `N = 729 + j` with `1 ≤ j ≤ 5`. Call a support point light if
`‖ψ x‖² < 1/729`. For a set `S` of five parties, the `243` classes of configurations with a given
restriction to `S` each carry weight `1/243 = 3/729`, so each contains at least `3` support points, at
most `j` of them contain `4` or more, and a light point lies only in a class with at least `4` points.
The weights sum to `1`, so there are at least `j + 1` light points. Any `j + 1` configurations are
separated by at most `j` parties; extending those to a set `S` of five parties puts the `j + 1` light
points into `j + 1` different classes with at least `4` points each, a contradiction.
-/

open scoped BigOperators
open Finset

namespace OpenQuantumProblem35
namespace AME113

variable {ψ : StateVector 11 3}

/-- Any finite set of configurations is separated by a set of at most `|P| - 1` parties. -/
lemma exists_separating (P : Finset (Config 11 3)) :
    ∃ T : Finset (Fin 11), T.card ≤ P.card - 1 ∧
      ∀ x ∈ P, ∀ y ∈ P, (∀ j ∈ T, x j = y j) → x = y := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a P ha ih =>
    obtain ⟨T, hT, hsep⟩ := ih
    by_cases hb : ∃ b ∈ P, ∀ j ∈ T, a j = b j
    · obtain ⟨b, hbP, hab⟩ := hb
      have hne : a ≠ b := fun h => ha (h ▸ hbP)
      obtain ⟨j0, hj0⟩ : ∃ j0, a j0 ≠ b j0 := Function.ne_iff.1 hne
      refine ⟨insert j0 T, ?_, ?_⟩
      · have hP : 1 ≤ P.card := card_pos.2 ⟨b, hbP⟩
        rw [card_insert_of_notMem ha]
        have := card_insert_le j0 T
        omega
      · have key : ∀ y ∈ P, (∀ j ∈ insert j0 T, a j = y j) → False := by
          intro y hy hay
          have hby : b = y := hsep b hbP y hy fun j hj =>
            (hab j hj).symm.trans (hay j (mem_insert_of_mem hj))
          exact hj0 (hby ▸ hay j0 (mem_insert_self _ _))
        intro x hx y hy hxy
        rcases mem_insert.1 hx with rfl | hxP <;> rcases mem_insert.1 hy with rfl | hyP
        · rfl
        · exact (key y hyP hxy).elim
        · exact (key x hxP fun j hj => (hxy j hj).symm).elim
        · exact hsep x hxP y hyP fun j hj => hxy j (mem_insert_of_mem hj)
    · push Not at hb
      refine ⟨T, ?_, ?_⟩
      · rw [card_insert_of_notMem ha]
        omega
      · intro x hx y hy hxy
        rcases mem_insert.1 hx with rfl | hxP <;> rcases mem_insert.1 hy with rfl | hyP
        · rfl
        · obtain ⟨j, hj, hne⟩ := hb y hyP
          exact (hne (hxy j hj)).elim
        · obtain ⟨j, hj, hne⟩ := hb x hxP
          exact (hne (hxy j hj).symm).elim
        · exact hsep x hxP y hyP hxy

/-- The support, as a finite set. -/
noncomputable def supp (ψ : StateVector 11 3) : Finset (Config 11 3) :=
  univ.filter fun x => ψ x ≠ 0

lemma ncard_eq_card_supp (ψ : StateVector 11 3) :
    {x : Config 11 3 | ψ x ≠ 0}.ncard = (supp ψ).card := by
  classical
  have : {x : Config 11 3 | ψ x ≠ 0} = ↑(supp ψ) := by ext x; simp [supp]
  rw [this, Set.ncard_coe_finset]

lemma sum_supp_eq_one (hψ : IsAME ψ) : ∑ x ∈ supp ψ, ‖ψ x‖ ^ 2 = 1 := by
  rw [← sum_normSq_eq_one hψ, supp, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · simp only [ne_eq, not_not] at h
    simp [h]

/-- A representative of the class of configurations with restriction `a` to `S`. -/
def classRep (S : Finset (Fin 11)) (a : S → Fin 3) : Config 11 3 :=
  fun j => if h : j ∈ S then a ⟨j, h⟩ else 0

lemma restrict_eq_iff (S : Finset (Fin 11)) (a : S → Fin 3) (y : Config 11 3) :
    (fun j : S => y j) = a ↔ ∀ j ∈ S, y j = classRep S a j := by
  constructor
  · rintro rfl j hj
    simp [classRep, hj]
  · intro h
    funext j
    have := h j j.2
    simpa [classRep, j.2] using this

/-- Each class of a five-party restriction carries weight `1/243` on the support. -/
lemma class_mass (hψ : IsAME ψ) (S : Finset (Fin 11)) (hS : S.card = 5) (a : S → Fin 3) :
    ∑ x ∈ (supp ψ).filter (fun x => (fun j : S => x j) = a), ‖ψ x‖ ^ 2 = 1 / 243 := by
  rw [← marginal_eq_of_card_eq_five hψ S hS (classRep S a), sum_filter, supp, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  have hiff := restrict_eq_iff S a y
  by_cases h1 : ψ y = 0
  · simp [h1]
  · by_cases h2 : (fun j : S => y j) = a
    · rw [if_pos h1, if_pos h2, if_pos (hiff.1 h2)]
    · rw [if_pos h1, if_neg h2, if_neg fun h => h2 (hiff.2 h)]

/-- **The support has `729` or at least `735` points.** -/
theorem ncard_support_eq_or_ge (hψ : IsAME ψ) :
    {x : Config 11 3 | ψ x ≠ 0}.ncard = 729 ∨ 735 ≤ {x : Config 11 3 | ψ x ≠ 0}.ncard := by
  classical
  rw [ncard_eq_card_supp]
  set D := supp ψ with hD
  have hN : 729 ≤ D.card := by rw [← ncard_eq_card_supp]; exact le_ncard_support hψ
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hlt⟩ := hcon
  set j := D.card - 729 with hj
  have hj1 : 1 ≤ j := by omega
  have hj5 : j ≤ 5 := by omega
  have hmass := sum_supp_eq_one hψ
  have hle : ∀ x, ‖ψ x‖ ^ 2 ≤ 1 / 729 := normSq_le hψ
  have hpos : ∀ x ∈ D, 0 < ‖ψ x‖ ^ 2 := by
    intro x hx
    have : ψ x ≠ 0 := (mem_filter.1 hx).2
    positivity
  -- light points
  set Lt := D.filter fun x => ‖ψ x‖ ^ 2 < 1 / 729 with hLt
  have hLt_card : j + 1 ≤ Lt.card := by
    set H := D.filter fun x => ¬ ‖ψ x‖ ^ 2 < 1 / 729 with hH
    have hcard : Lt.card + H.card = D.card := card_filter_add_card_filter_not _
    have hsplit : ∑ x ∈ Lt, ‖ψ x‖ ^ 2 + ∑ x ∈ H, ‖ψ x‖ ^ 2 = ∑ x ∈ D, ‖ψ x‖ ^ 2 :=
      sum_filter_add_sum_filter_not D _ _
    have hheavy : ∑ x ∈ H, ‖ψ x‖ ^ 2 = H.card * (1 / 729 : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun x hx => ?_
      exact le_antisymm (hle x) (not_lt.1 (mem_filter.1 hx).2)
    rw [hheavy, hmass] at hsplit
    by_contra hsmall
    push Not at hsmall
    have hH729 : 729 ≤ H.card := by omega
    have hHr : (729 : ℝ) ≤ H.card := by exact_mod_cast hH729
    have hLnn : 0 ≤ ∑ x ∈ Lt, ‖ψ x‖ ^ 2 := sum_nonneg fun x _ => by positivity
    have hsum0 : ∑ x ∈ Lt, ‖ψ x‖ ^ 2 = 0 := by linarith
    have hLempty : Lt = ∅ := by
      by_contra hne'
      have := sum_pos (fun x hx => hpos x (mem_filter.1 hx).1) (nonempty_iff_ne_empty.2 hne')
      linarith
    have hHc : (H.card : ℝ) = 729 := by
      rw [hsum0] at hsplit
      linarith
    have hHc' : H.card = 729 := by exact_mod_cast hHc
    rw [hLempty, card_empty] at hcard
    omega
  -- j + 1 light points and a five-set separating them
  obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq hLt_card
  obtain ⟨T, hT, hsep⟩ := exists_separating P
  obtain ⟨S, hTS, hS⟩ : ∃ S : Finset (Fin 11), T ⊆ S ∧ S.card = 5 :=
    exists_superset_card_eq (s := T) (n := 5) (by omega) (by simp)
  -- classes of the restriction to `S`
  set r : Config 11 3 → (S → Fin 3) := fun x j => x j with hr
  set fib : (S → Fin 3) → Finset (Config 11 3) := fun a => D.filter fun x => r x = a with hfib
  have hfib3 : ∀ a, 3 ≤ (fib a).card := by
    intro a
    have hm := class_mass hψ S hS a
    have hsum : ∑ x ∈ fib a, ‖ψ x‖ ^ 2 ≤ (fib a).card * (1 / 729 : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => hle x
    have : (3 : ℝ) ≤ (fib a).card := by
      have : ∑ x ∈ fib a, ‖ψ x‖ ^ 2 = 1 / 243 := hm
      linarith
    exact_mod_cast this
  have hfib4 : ∀ x ∈ Lt, 4 ≤ (fib (r x)).card := by
    intro x hx
    by_contra hsmall
    push Not at hsmall
    have hm := class_mass hψ S hS (r x)
    have hxf : x ∈ fib (r x) := mem_filter.2 ⟨(mem_filter.1 hx).1, rfl⟩
    have hlt : ∑ y ∈ fib (r x), ‖ψ y‖ ^ 2 < ∑ y ∈ fib (r x), (1 / 729 : ℝ) :=
      sum_lt_sum (fun y _ => hle y) ⟨x, hxf, (mem_filter.1 hx).2⟩
    rw [sum_const, nsmul_eq_mul] at hlt
    have : ((fib (r x)).card : ℝ) ≤ 3 := by exact_mod_cast (by omega : (fib (r x)).card ≤ 3)
    have : ∑ y ∈ fib (r x), ‖ψ y‖ ^ 2 = 1 / 243 := hm
    linarith
  -- at most `j` classes have four or more points
  set A4 := (univ : Finset (S → Fin 3)).filter fun a => 4 ≤ (fib a).card with hA4
  have hA4card : A4.card ≤ j := by
    have htot : ∑ a : S → Fin 3, (fib a).card = D.card :=
      (card_eq_sum_card_fiberwise (f := r) (s := D) (t := univ) (fun _ _ => mem_univ _)).symm
    have hclasses : Fintype.card (S → Fin 3) = 243 := by
      rw [Fintype.card_fun, Fintype.card_coe, hS, Fintype.card_fin]
      norm_num
    have h1 : ∑ a : S → Fin 3, ((fib a).card - 3) = j := by
      have : ∑ a : S → Fin 3, ((fib a).card - 3) + ∑ a : S → Fin 3, 3 =
          ∑ a : S → Fin 3, (fib a).card := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun a _ => Nat.sub_add_cancel (hfib3 a)
      rw [sum_const, card_univ, hclasses, smul_eq_mul, htot] at this
      omega
    have h2 : A4.card ≤ ∑ a : S → Fin 3, ((fib a).card - 3) := by
      rw [card_eq_sum_ones, hA4, sum_filter]
      exact sum_le_sum fun a _ => by split_ifs with h <;> omega
    omega
  -- the light points of `P` land in different classes of `A4`
  have hinj : Set.InjOn r P := by
    intro x hx y hy hxy
    apply hsep x hx y hy
    intro j hj
    have := congrFun hxy ⟨j, hTS hj⟩
    simpa [hr] using this
  have hmaps : ∀ x ∈ P, r x ∈ A4 := fun x hx =>
    mem_filter.2 ⟨mem_univ _, hfib4 x (hPsub hx)⟩
  have := card_le_card_of_injOn r hmaps hinj
  omega

/-- If the support has exactly `729` points, it is a code of minimum distance at least `5`. -/
theorem five_le_hammingDist_of_ncard_eq (hψ : IsAME ψ)
    (h729 : {x : Config 11 3 | ψ x ≠ 0}.ncard = 729) {x y : Config 11 3} (hx : ψ x ≠ 0)
    (hy : ψ y ≠ 0) (hxy : x ≠ y) : 5 ≤ hammingDist x y := by
  classical
  rw [ncard_eq_card_supp] at h729
  have hle : ∀ z, ‖ψ z‖ ^ 2 ≤ 1 / 729 := normSq_le hψ
  have hheavy : ∀ z ∈ supp ψ, ‖ψ z‖ ^ 2 = 1 / 729 := by
    have h0 : ∑ z ∈ supp ψ, (1 / 729 - ‖ψ z‖ ^ 2) = 0 := by
      rw [sum_sub_distrib, sum_supp_eq_one hψ, sum_const, h729, nsmul_eq_mul]
      norm_num
    intro z hz
    have := (sum_eq_zero_iff_of_nonneg fun z _ => sub_nonneg.2 (hle z)).1 h0 z hz
    linarith
  have hxh := hheavy x (mem_filter.2 ⟨mem_univ _, hx⟩)
  by_contra hlt
  push Not at hlt
  have h1 : 1 ≤ hammingDist x y := Nat.one_le_iff_ne_zero.2 fun h => hxy (hammingDist_eq_zero.1 h)
  have hmem : hammingDist x y ∈ ({1, 2, 3, 4, 7, 10} : Finset ℕ) := by
    have : hammingDist x y = 1 ∨ hammingDist x y = 2 ∨ hammingDist x y = 3 ∨
        hammingDist x y = 4 := by omega
    rcases this with h | h | h | h <;> simp [h]
  exact hy (eq_zero_of_normSq_eq hψ hxh hmem)

end AME113
end OpenQuantumProblem35
