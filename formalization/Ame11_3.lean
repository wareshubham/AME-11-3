import Ame11_3.CodewordStabilized
import Ame11_3.TwoQutritWeyl
import Ame11_3.WeylZeroPatterns
import Ame11_3.JointWeylCaps
import Ame11_3.ThreeLogicalWeyl
import Ame11_3.FourCopyPairMoments
import Ame11_3.FourCopyPairOverlaps
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Ame11_3

abbrev Site := Fin 11
abbrev Word := Site → Fin 3

/-- Two words have the same measurement outcome on the given sites. -/
def agrees (s : Finset Site) (x y : Word) : Prop := ∀ j ∈ s, x j = y j

noncomputable section

open Classical

/-- Probability of the outcome specified by a word on a subset of sites. -/
def mass (p : Word → ℝ) (s : Finset Site) (x : Word) : ℝ :=
  ∑ y : Word, if agrees s x y then p y else 0

/-- The diagonal constraints on the subsystem marginals of an AME state. -/
def UniformMarginals (p : Word → ℝ) : Prop :=
  ∀ s : Finset Site, s.card ≤ 5 → ∀ x : Word, mass p s x = 1 / (3 : ℝ) ^ s.card

private def otherSites (i : Site) : Finset Site := Finset.univ.erase i

private def matchingSites (i : Site) (x y : Word) : Finset Site :=
  (otherSites i).filter (fun j => x j = y j)

private theorem card_otherSites (i : Site) : (otherSites i).card = 10 := by
  simp [otherSites, Finset.card_erase_of_mem]

private theorem card_matchingSites_le (i : Site) (x y : Word) :
    (matchingSites i x y).card ≤ 10 := by
  rw [← card_otherSites i]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem agrees_insert_iff (s : Finset Site) (i : Site) (x y : Word) :
    agrees (insert i s) x y ↔ x i = y i ∧ agrees s x y := by
  simp [agrees, Finset.forall_mem_insert]

private theorem filter_agrees_powerset (i : Site) (x y : Word) (k : ℕ) :
    ((otherSites i).powersetCard k).filter (fun s => agrees s x y) =
      (matchingSites i x y).powersetCard k := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_powersetCard, matchingSites]
  unfold agrees
  constructor
  · rintro ⟨⟨hsub, hcard⟩, heq⟩
    exact ⟨fun j hj => Finset.mem_filter.mpr ⟨hsub hj, heq j hj⟩, hcard⟩
  · rintro ⟨hsub, hcard⟩
    exact ⟨⟨fun j hj => (Finset.mem_filter.mp (hsub hj)).1, hcard⟩,
      fun j hj => (Finset.mem_filter.mp (hsub hj)).2⟩

private def restrictedSum (p : Word → ℝ) (i : Site) (x : Word) (f : ℕ → ℝ) : ℝ :=
  ∑ y : Word, if x i = y i then p y * f (matchingSites i x y).card else 0

private theorem matchingMoment {p : Word → ℝ} (hp : UniformMarginals p)
    (i : Site) (x : Word) (k : ℕ) (hk : k ≤ 4) :
    restrictedSum p i x (fun n => (n.choose k : ℝ)) =
      (Nat.choose 10 k : ℝ) * (1 / (3 : ℝ) ^ (k + 1)) := by
  let sets := (otherSites i).powersetCard k
  calc
    restrictedSum p i x (fun n => (n.choose k : ℝ)) =
        ∑ y : Word, ∑ s ∈ sets, if agrees (insert i s) x y then p y else 0 := by
      unfold restrictedSum
      apply Finset.sum_congr rfl
      intro y _
      simp only [agrees_insert_iff]
      by_cases h : x i = y i
      · simp only [h, true_and, if_true]
        rw [← Finset.sum_filter, show sets.filter (fun s => agrees s x y) =
          (matchingSites i x y).powersetCard k from filter_agrees_powerset i x y k]
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
      · simp [h]
    _ = ∑ s ∈ sets, mass p (insert i s) x := by
      rw [Finset.sum_comm]
      rfl
    _ = ∑ _s ∈ sets, (1 / (3 : ℝ) ^ (k + 1)) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_powersetCard.mp hs
      have hi : i ∉ s := by
        intro hi
        simpa [otherSites] using hs'.1 hi
      have hcard : (insert i s).card = k + 1 := by
        rw [Finset.card_insert_of_not_mem hi, hs'.2]
      rw [hp _ (by omega), hcard]
    _ = _ := by
      simp [sets, Finset.card_powersetCard, card_otherSites, nsmul_eq_mul]

/-- The polynomial in the number of matches on the ten remaining sites. -/
private def certificate (n : ℕ) : ℝ :=
  (5 - (n : ℝ)) * (4 - (n : ℝ)) * (2 - (n : ℝ)) * (1 - (n : ℝ))

private theorem certificate_nonneg {n : ℕ} (hn : n ≤ 10) : 0 ≤ certificate n := by
  interval_cases n <;> norm_num [certificate]

private def chooseBasis (a b c d e : ℝ) (n : ℕ) : ℝ :=
  a * (n.choose 0 : ℝ) + b * (n.choose 1 : ℝ) + c * (n.choose 2 : ℝ) +
    d * (n.choose 3 : ℝ) + e * (n.choose 4 : ℝ)

private theorem chooseBasisExpectation {p : Word → ℝ} (hp : UniformMarginals p)
    (i : Site) (x : Word) (a b c d e : ℝ) :
    restrictedSum p i x (chooseBasis a b c d e) =
      a * (1 / 3) + b * (10 / 9) + c * (45 / 27) + d * (120 / 81) + e * (210 / 243) := by
  let moment := fun k => restrictedSum p i x (fun n => (n.choose k : ℝ))
  have h (k : ℕ) (hk : k ≤ 4) := matchingMoment hp i x k hk
  calc
    restrictedSum p i x (chooseBasis a b c d e) =
        a * moment 0 + b * moment 1 + c * moment 2 +
          d * moment 3 + e * moment 4 := by
      simp only [moment, restrictedSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases heq : x i = y i
      · simp only [if_pos heq, chooseBasis]
        ring
      · simp [heq]
    _ = _ := by
      simp only [moment, h 0 (by decide), h 1 (by decide), h 2 (by decide),
        h 3 (by decide), h 4 (by decide)]
      norm_num [Nat.choose]

private theorem certificate_expansion {n : ℕ} (hn : n ≤ 10) :
    certificate n = chooseBasis 40 (-40) 40 (-36) 24 n := by
  interval_cases n <;> norm_num [certificate, chooseBasis, Nat.choose]

private theorem certificateExpectation {p : Word → ℝ} (hp : UniformMarginals p)
    (i : Site) (x : Word) : restrictedSum p i x certificate = 80 / 27 := by
  calc
    restrictedSum p i x certificate = restrictedSum p i x (chooseBasis 40 (-40) 40 (-36) 24) := by
      unfold restrictedSum
      apply Finset.sum_congr rfl
      intro y _
      rw [certificate_expansion (card_matchingSites_le i x y)]
    _ = _ := by
      rw [chooseBasisExpectation hp]
      norm_num

/-- A five-wise uniform probability distribution assigns at most 1/729 to any word. -/
theorem probability_le {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (x : Word) : p x ≤ 1 / 729 := by
  let i : Site := 0
  have hsum := certificateExpectation hp i x
  have hcard : (matchingSites i x x).card = 10 := by
    simp [matchingSites, card_otherSites]
  have hsingle : p x * 2160 ≤ restrictedSum p i x certificate := by
    unfold restrictedSum
    calc
      p x * 2160 = (if x i = x i then p x * certificate (matchingSites i x x).card else 0) := by
        rw [if_pos rfl, hcard]
        norm_num [certificate]
      _ ≤ _ := Finset.single_le_sum (s := (Finset.univ : Finset Word))
        (f := fun y => if x i = y i then p y * certificate (matchingSites i x y).card else 0)
        (fun y _ => by
          dsimp only
          split
          · exact mul_nonneg (hnonneg y) (certificate_nonneg (card_matchingSites_le i x y))
          · exact le_rfl)
        (Finset.mem_univ x)
  rw [hsum] at hsingle
  linarith

def support (p : Word → ℝ) : Finset Word := Finset.univ.filter (fun x => 0 < p x)

private theorem mem_support {p : Word → ℝ} {x : Word} :
    x ∈ support p ↔ 0 < p x := by simp [support]

def fiber (p : Word → ℝ) (s : Finset Site) (x : Word) : Finset Word :=
  (support p).filter (agrees s x)

private theorem sum_fiber_eq_mass {p : Word → ℝ} (hnonneg : ∀ x, 0 ≤ p x)
    (s : Finset Site) (x : Word) : ∑ y ∈ fiber p s x, p y = mass p s x := by
  simp only [fiber, support, mass, Finset.filter_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : 0 < p y
  · simp [h]
  · have hy : p y = 0 := le_antisymm (le_of_not_gt h) (hnonneg y)
    simp [hy]

/-- Every five-site outcome has at least three nonzero completions. -/
theorem three_completions {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (s : Finset Site) (hs : s.card = 5) (x : Word) :
    3 ≤ (fiber p s x).card := by
  have hmass := hp s (by omega) x
  rw [hs] at hmass
  have hbound : (∑ y ∈ fiber p s x, p y) ≤
      ∑ _y ∈ fiber p s x, (1 / 729 : ℝ) :=
    Finset.sum_le_sum (fun y _ => probability_le hp hnonneg y)
  rw [sum_fiber_eq_mass hnonneg, hmass, Finset.sum_const, nsmul_eq_mul] at hbound
  have hreal : (3 : ℝ) ≤ ((fiber p s x).card : ℝ) := by
    norm_num at hbound
    linarith
  exact_mod_cast hreal

private theorem agrees_symm {s : Finset Site} {x y : Word}
    (h : agrees s x y) : agrees s y x := fun j hj => (h j hj).symm

private theorem agrees_trans {s : Finset Site} {x y z : Word}
    (hxy : agrees s x y) (hyz : agrees s y z) : agrees s x z :=
  fun j hj => (hxy j hj).trans (hyz j hj)

private def separates (s : Finset Site) (a : Finset Word) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, agrees s x y → x = y

private theorem separates_mono {s t : Finset Site} {a : Finset Word}
    (hst : s ⊆ t) (h : separates s a) : separates t a :=
  fun x hx y hy heq => h x hx y hy (fun j hj => heq j (hst hj))

private theorem exists_separating_sites (a : Finset Word) :
    ∃ s : Finset Site, s.card ≤ a.card - 1 ∧ separates s a := by
  induction a using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [separates]⟩
  | @insert x a hxa ih =>
    obtain ⟨s, hsc, hs⟩ := ih
    have extend {t : Finset Site} (ht : separates t a)
        (hnew : ∀ y ∈ a, ¬ agrees t x y) : separates t (insert x a) := by
      intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with hyx | hya
      · subst y
        rcases Finset.mem_insert.mp hz with hzx | hza
        · exact hzx.symm
        · exact (hnew z hza hyz).elim
      · rcases Finset.mem_insert.mp hz with hzx | hza
        · subst z
          exact (hnew y hya (agrees_symm hyz)).elim
        · exact ht y hya z hza hyz
    by_cases hc : ∃ y ∈ a, agrees s x y
    · obtain ⟨y, hy, hxy⟩ := hc
      have hne : x ≠ y := fun h => hxa (h ▸ hy)
      obtain ⟨j, hj⟩ : ∃ j : Site, x j ≠ y j := by
        exact not_forall.mp (fun h => hne (funext h))
      refine ⟨insert j s, ?_, extend (separates_mono (Finset.subset_insert _ _) hs) ?_⟩
      · rw [Finset.card_insert_of_not_mem hxa]
        have hpos := Finset.card_pos.mpr ⟨y, hy⟩
        have hcard := Finset.card_insert_le j s
        omega
      · intro z hz hxz
        have heq := (agrees_insert_iff s j x z).mp hxz
        have hyz := hs y hy z hz (agrees_trans (agrees_symm hxy) heq.2)
        exact hj (hyz ▸ heq.1)
    · refine ⟨s, ?_, extend hs ?_⟩
      · rw [Finset.card_insert_of_not_mem hxa]
        omega
      · intro y hy hxy
        exact hc ⟨y, hy, hxy⟩

private def deficit (p : Word → ℝ) (x : Word) : ℝ :=
  if 0 < p x then 1 - 729 * p x else 0

private theorem deficit_nonneg {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (x : Word) : 0 ≤ deficit p x := by
  unfold deficit
  split
  · linarith [probability_le hp hnonneg x]
  · exact le_rfl

private theorem sum_deficit {p : Word → ℝ} (hnonneg : ∀ x, 0 ≤ p x)
    (s : Finset Site) (x : Word) :
    (∑ y : Word, if agrees s x y then deficit p y else 0) =
      ((fiber p s x).card : ℝ) - 729 * mass p s x := by
  calc
    _ = ∑ y ∈ fiber p s x, (1 - 729 * p y) := by
      simp only [fiber, support, deficit, Finset.filter_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases ha : agrees s x y <;> by_cases hp : 0 < p y <;> simp [ha, hp]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fiber_eq_mass hnonneg]
      simp

private theorem sum_deficit_all {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) :
    (∑ y : Word, deficit p y) = ((support p).card : ℝ) - 729 := by
  let x : Word := fun _ => 0
  have he := sum_deficit hnonneg ∅ x
  have hm := hp ∅ (by simp) x
  norm_num at hm
  have hf : fiber p ∅ x = support p := by
    ext y
    simp [fiber, agrees]
  simpa [agrees, hf, hm] using he

private theorem positive_deficit_fiber {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (s : Finset Site) (hs : s.card = 5)
    (x : Word) (hx : 0 < deficit p x) :
    1 ≤ ∑ y : Word, if agrees s x y then deficit p y else 0 := by
  have hl : deficit p x ≤ ∑ y : Word, if agrees s x y then deficit p y else 0 := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset Word))
      (f := fun y => if agrees s x y then deficit p y else 0)
      (fun y _ => by
        dsimp only
        split
        · exact deficit_nonneg hp hnonneg y
        · exact le_rfl)
      (Finset.mem_univ x)
    simpa [agrees] using hh
  rw [sum_deficit hnonneg, hp s (by omega) x, hs] at hl ⊢
  have hthree : (3 : ℝ) < ((fiber p s x).card : ℝ) := by
    norm_num at hl
    linarith
  have hn : 3 < (fiber p s x).card := by exact_mod_cast hthree
  have hfour : (4 : ℝ) ≤ ((fiber p s x).card : ℝ) := by
    exact_mod_cast (show 4 ≤ (fiber p s x).card by omega)
  norm_num
  linarith

/-- Five-wise uniform probabilities rule out support sizes 730 through 734. -/
theorem support_gap {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 5)
    (hcard : (support p).card = 729 + r) : False := by
  have htotal : (∑ y : Word, deficit p y) = (r : ℝ) := by
    rw [sum_deficit_all hp hnonneg, hcard]
    push_cast
    ring
  let positive := (Finset.univ : Finset Word).filter (fun x => 0 < deficit p x)
  have hpos : positive.Nonempty := by
    by_contra hempty
    have hz (x : Word) : deficit p x = 0 := by
      have hnot : ¬ 0 < deficit p x := by
        intro hx
        exact hempty ⟨x, by simp [positive, hx]⟩
      exact le_antisymm (le_of_not_gt hnot) (deficit_nonneg hp hnonneg x)
    have hrreal : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    simp [hz] at htotal
    linarith
  have hcount : r + 1 ≤ positive.card := by
    have hsum : (∑ y ∈ positive, deficit p y) = (r : ℝ) := by
      rw [← htotal]
      simp only [positive, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      split
      · rfl
      · exact le_antisymm (le_of_not_gt ‹¬ 0 < deficit p y›) (deficit_nonneg hp hnonneg y) |>.symm
    have hlt : (r : ℝ) < (positive.card : ℝ) := by
      rw [← hsum]
      calc
        _ < ∑ _y ∈ positive, (1 : ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty hpos
          intro y hy
          have hy' : 0 < deficit p y := (Finset.mem_filter.mp hy).2
          unfold deficit at hy' ⊢
          by_cases hw : 0 < p y
          · rw [if_pos hw]
            linarith
          · simp [hw] at hy'
        _ = _ := by simp
    have hlt' : r < positive.card := by exact_mod_cast hlt
    omega
  obtain ⟨a, ha, hacard⟩ := Finset.exists_subset_card_eq hcount
  obtain ⟨s, hs, hsep⟩ := exists_separating_sites a
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s)
    (show s.card ≤ 5 by omega) (show 5 ≤ (Finset.univ : Finset Site).card by decide)
  have hsep' := separates_mono hst hsep
  have hlow : (a.card : ℝ) ≤
      ∑ x ∈ a, ∑ y : Word, if agrees t x y then deficit p y else 0 := by
    rw [← mul_one (a.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun x hx =>
      positive_deficit_fiber hp hnonneg t ht x (Finset.mem_filter.mp (ha hx)).2)
  have hupper :
      (∑ x ∈ a, ∑ y : Word, if agrees t x y then deficit p y else 0) ≤
        ∑ y : Word, deficit p y := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro y _
    by_cases hex : ∃ x ∈ a, agrees t x y
    · obtain ⟨x, hx, hxy⟩ := hex
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp [hxy]
      · intro z hz hzx
        have hn : ¬ agrees t z y := fun hzy =>
          hzx (hsep' z hz x hx (agrees_trans hzy (agrees_symm hxy)))
        simp [hn]
    · have hn (x : Word) (hx : x ∈ a) : ¬ agrees t x y := fun hh => hex ⟨x, hx, hh⟩
      simpa [Finset.sum_eq_zero (fun x hx => if_neg (hn x hx))] using deficit_nonneg hp hnonneg y
  rw [htotal] at hupper
  have hc := hlow.trans hupper
  rw [hacard] at hc
  push_cast at hc
  linarith


/-- A distribution with 729 words must assign exactly 1/729 to each support word. -/
theorem probability_eq_of_support_card {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (hcard : (support p).card = 729)
    {x : Word} (hx : x ∈ support p) : p x = 1 / 729 := by
  have htotal := sum_deficit_all hp hnonneg
  rw [hcard] at htotal
  norm_num at htotal
  have hle : deficit p x ≤ ∑ y : Word, deficit p y :=
    Finset.single_le_sum (fun y _ => deficit_nonneg hp hnonneg y) (Finset.mem_univ x)
  rw [htotal] at hle
  have hx' : 0 < p x := mem_support.mp hx
  rw [deficit, if_pos hx'] at hle
  linarith [probability_le hp hnonneg x]

/-- Any five-wise uniform distribution has support size 729 or at least 735. -/
theorem support_size {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) : (support p).card = 729 ∨ 735 ≤ (support p).card := by
  have htotal := sum_deficit_all hp hnonneg
  have hnon : 0 ≤ ∑ x : Word, deficit p x :=
    Finset.sum_nonneg (fun _ _ => deficit_nonneg hp hnonneg _)
  have hr : (729 : ℝ) ≤ ((support p).card : ℝ) := by linarith
  have hn : 729 ≤ (support p).card := by exact_mod_cast hr
  by_contra! h
  exact support_gap hp hnonneg (r := (support p).card - 729)
    (by omega) (by omega) (by omega)

/-- If a target atom saturates the bound, the other words sharing a site have only the
four matching counts allowed by the certificate. -/
theorem allowed_matching_counts {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (i : Site) {x y : Word} (hxy : y ≠ x)
    (hmatch : x i = y i) (hy : 0 < p y) (hx : p x = 1 / 729) :
    let m := ((Finset.univ.erase i).filter (fun j => x j = y j)).card
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 := by
  let f (z : Word) : ℝ :=
    if x i = z i then p z * certificate (matchingSites i x z).card else 0
  have hfn (z : Word) : 0 ≤ f z := by
    unfold f
    split
    · exact mul_nonneg (hnonneg z) (certificate_nonneg (card_matchingSites_le i x z))
    · exact le_rfl
  have hall : (∑ z : Word, f z) = 80 / 27 := certificateExpectation hp i x
  have hfx : f x = 80 / 27 := by
    have hcard : (matchingSites i x x).card = 10 := by simp [matchingSites, card_otherSites]
    norm_num [f, hcard, certificate, hx]
  have hrest := (Finset.univ : Finset Word).sum_erase_add f (Finset.mem_univ x)
  rw [hall, hfx] at hrest
  have hle : f y ≤ ∑ z ∈ Finset.univ.erase x, f z :=
    Finset.single_le_sum (fun z _ => hfn z) (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ y⟩)
  have hzero : f y = 0 := by linarith [hfn y]
  have hcert : certificate (matchingSites i x y).card = 0 := by
    simp only [f, if_pos hmatch] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hy)
  have roots (n : ℕ) (hle : n ≤ 10) (hn : certificate n = 0) :
      n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 := by
    interval_cases n <;> norm_num [certificate] at hn ⊢
  exact roots _ (card_matchingSites_le i x y) hcert

/-- At the 729-word boundary, distinct support words differ in at least five sites. -/
theorem support_minimum_distance {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (hcard : (support p).card = 729)
    {x y : Word} (hx : x ∈ support p) (hy : y ∈ support p) (hne : x ≠ y) :
    5 ≤ ((Finset.univ : Finset Site).filter (fun j => x j ≠ y j)).card := by
  let equal := (Finset.univ : Finset Site).filter (fun j => x j = y j)
  have heq : equal.card ≤ 6 := by
    by_contra! hlarge
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < equal.card by omega)
    have hi' : x i = y i := (Finset.mem_filter.mp hi).2
    have hcount := allowed_matching_counts hp hnonneg i hne.symm hi'
      (mem_support.mp hy) (probability_eq_of_support_card hp hnonneg hcard hx)
    have hsub : equal.erase i ⊆ matchingSites i x y := by
      intro j hj
      have hmem := Finset.mem_erase.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hmem.1, Finset.mem_univ j⟩, (Finset.mem_filter.mp hmem.2).2⟩
    have hcards := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi] at hcards
    change (matchingSites i x y).card = 1 ∨ (matchingSites i x y).card = 2 ∨
      (matchingSites i x y).card = 4 ∨ (matchingSites i x y).card = 5 at hcount
    omega
  have hpartition :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset Site))
      (fun j => x j = y j)
  have huniv : (Finset.univ : Finset Site).card = 11 := by simp
  have hsum : equal.card + ((Finset.univ : Finset Site).filter (fun j => x j ≠ y j)).card = 11 :=
    hpartition.trans huniv
  omega

private def distanceFivePolynomial (n : ℕ) : ℝ :=
  ((n : ℝ) - 10) * ((n : ℝ) - 4) * ((n : ℝ) - 2) * ((n : ℝ) - 1)

private theorem distanceFiveExpectation {p : Word → ℝ} (hp : UniformMarginals p)
    (i : Site) (x : Word) : restrictedSum p i x distanceFivePolynomial = -160 / 27 := by
  have expansion {n : ℕ} (hn : n ≤ 10) :
      distanceFivePolynomial n = chooseBasis 80 (-80) 80 (-66) 24 n := by
    interval_cases n <;> norm_num [distanceFivePolynomial, chooseBasis, Nat.choose]
  calc
    restrictedSum p i x distanceFivePolynomial =
        restrictedSum p i x (chooseBasis 80 (-80) 80 (-66) 24) := by
      unfold restrictedSum
      apply Finset.sum_congr rfl
      intro y _
      rw [expansion (card_matchingSites_le i x y)]
    _ = _ := by
      rw [chooseBasisExpectation hp]
      norm_num

/-- Each saturated atom has a support word at distance five sharing the specified site. -/
theorem exists_distance_five {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (i : Site) {x : Word} (hx : p x = 1 / 729) :
    ∃ y ∈ support p, x i = y i ∧ (matchingSites i x y).card = 5 := by
  by_contra hn
  have hsum : restrictedSum p i x distanceFivePolynomial = 0 := by
    unfold restrictedSum
    apply Finset.sum_eq_zero
    intro y _
    by_cases hmatch : x i = y i
    · rw [if_pos hmatch]
      by_cases hy : 0 < p y
      · have hym : y ∈ support p := by simp [support, hy]
        by_cases hxy : y = x
        · subst y
          have hcard : (matchingSites i x x).card = 10 := by simp [matchingSites, card_otherSites]
          simp [hcard, distanceFivePolynomial]
        · have ha := allowed_matching_counts hp hnonneg i hxy hmatch hy hx
          change (matchingSites i x y).card = 1 ∨ (matchingSites i x y).card = 2 ∨
            (matchingSites i x y).card = 4 ∨ (matchingSites i x y).card = 5 at ha
          rcases ha with ha | ha | ha | ha
          · norm_num [ha, distanceFivePolynomial]
          · norm_num [ha, distanceFivePolynomial]
          · norm_num [ha, distanceFivePolynomial]
          · exact (hn ⟨y, hym, hmatch, ha⟩).elim
      · have hzero := le_antisymm (le_of_not_gt hy) (hnonneg y)
        simp [hzero]
    · simp [hmatch]
  rw [distanceFiveExpectation hp] at hsum
  norm_num at hsum

/-- Computational-basis matrix element of the reduced density matrix. -/
def marginalEntry (psi : Word → ℂ) (s : Finset Site) (x z : Word) : ℂ :=
  ∑ y : Word, if agrees s x y then
    psi y * star (psi (fun j => if j ∈ s then z j else y j)) else 0

/-- All marginals on at most five sites are maximally mixed. -/
def IsAME (psi : Word → ℂ) : Prop :=
  ∀ s : Finset Site, s.card ≤ 5 → ∀ x z : Word,
    marginalEntry psi s x z = if agrees s x z then (1 : ℂ) / 3 ^ s.card else 0

private theorem uniform_of_ame {psi : Word → ℂ} (h : IsAME psi) :
    UniformMarginals (Complex.normSq ∘ psi) := by
  intro s hs x
  have hh := h s hs x x
  have he : marginalEntry psi s x x = (mass (Complex.normSq ∘ psi) s x : ℂ) := by
    unfold marginalEntry mass
    change _ = Complex.ofRealHom (∑ y : Word, if agrees s x y then _ else 0)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : agrees s x y
    · have hy' : (fun j => if j ∈ s then x j else y j) = y := by
        funext j
        split
        · exact hy j ‹j ∈ s›
        · rfl
      simp [hy, hy', Complex.mul_conj]
    · simp [hy]
  have hrefl : agrees s x x := fun _ _ => rfl
  rw [he, if_pos hrefl] at hh
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
    Complex.ofReal_ofNat] using hh

/-- An AME state has squared amplitude at most 1/729 at every basis word. -/
theorem ame_probability_le {psi : Word → ℂ} (h : IsAME psi) (x : Word) :
    Complex.normSq (psi x) ≤ 1 / 729 :=
  probability_le (uniform_of_ame h) (fun x => Complex.normSq_nonneg (psi x)) x

/-- The support size of an AME state is either 729 or at least 735. -/
theorem ame_support_size {psi : Word → ℂ} (h : IsAME psi) :
    (support (Complex.normSq ∘ psi)).card = 729 ∨
      735 ≤ (support (Complex.normSq ∘ psi)).card :=
  support_size (uniform_of_ame h) (fun x => Complex.normSq_nonneg (psi x))



/-- Equivalence under a permutation of sites and an independent permutation of
the three symbols at each site. -/
def CodeEquivalent (a b : Finset Word) : Prop :=
  ∃ sites : Site ≃ Site, ∃ symbols : Site → (Fin 3 ≃ Fin 3),
    ∀ x : Word, x ∈ a ↔ (fun j => symbols j (x (sites j))) ∈ b

/-- Separates the finite probability argument from the classical uniqueness theorem
for unrestricted ternary codes of length eleven, size 729 and distance at least five. -/
theorem golay_support_of_uniqueness {golay : Finset Word}
    (uniqueness : ∀ a : Finset Word, a.card = 729 →
      (∀ x ∈ a, ∀ y ∈ a, x ≠ y →
        5 ≤ ((Finset.univ : Finset Site).filter (fun j => x j ≠ y j)).card) →
      CodeEquivalent a golay)
    {psi : Word → ℂ} (h : IsAME psi)
    (hcard : (support (Complex.normSq ∘ psi)).card = 729) :
    CodeEquivalent (support (Complex.normSq ∘ psi)) golay := by
  apply uniqueness _ hcard
  intro x hx y hy hne
  exact support_minimum_distance (uniform_of_ame h) (fun x => Complex.normSq_nonneg (psi x))
    hcard hx hy hne

/-- Nonnegative amplitudes cannot realize AME(11,3). -/
theorem no_ame_nonnegative {psi : Word → ℝ} (hpsi : ∀ x, 0 ≤ psi x) :
    ¬ IsAME (fun x => (psi x : ℂ)) := by
  intro h
  let p : Word → ℝ := fun x => Complex.normSq (psi x : ℂ)
  have hp : UniformMarginals p := uniform_of_ame h
  have hnonneg (x : Word) : 0 ≤ p x := Complex.normSq_nonneg _
  have positive (x : Word) (hx : x ∈ support p) : 0 < psi x := by
    have hx' : 0 < p x := mem_support.mp hx
    by_contra! hn
    have he : psi x = 0 := le_antisymm hn (hpsi x)
    simp [p, he] at hx'
  have injectiveOnSix (t : Finset Site) (ht : t.card = 6) {x y : Word}
      (hx : x ∈ support p) (hy : y ∈ support p) (hxy : agrees t x y) : x = y := by
    by_contra hne
    let s := (Finset.univ : Finset Site) \ t
    have hs : s.card = 5 := by simp [s, Finset.card_sdiff (Finset.subset_univ t), ht]
    have hnot : ¬ agrees s x y := by
      intro he
      apply hne
      funext j
      by_cases hj : j ∈ t
      · exact hxy j hj
      · exact he j (by simp [s, hj])
    let merge (z : Word) : Word := fun j => if j ∈ s then y j else z j
    have hmerge : merge x = y := by
      funext j
      by_cases hj : j ∈ t
      · simpa [merge, s, hj] using hxy j hj
      · simp [merge, s, hj]
    have hz := h s (by omega) x y
    rw [if_neg hnot] at hz
    let f (z : Word) : ℝ := if agrees s x z then psi z * psi (merge z) else 0
    have hsumC : (∑ z : Word, (f z : ℂ)) = 0 := by
      rw [← hz]
      unfold marginalEntry
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz' : agrees s x z
      · simp [f, hz', merge, Complex.star_def]
      · simp [f, hz']
    have hsum : (∑ z : Word, f z) = 0 := by
      have he : (Complex.ofRealHom (∑ z : Word, f z)) = 0 := by
        rw [map_sum]
        exact hsumC
      change ((∑ z : Word, f z : ℝ) : ℂ) = 0 at he
      exact_mod_cast he
    have hle : f x ≤ (∑ z : Word, f z) := by
      apply Finset.single_le_sum _ (Finset.mem_univ x)
      intro z _
      unfold f
      split
      · exact mul_nonneg (hpsi z) (hpsi (merge z))
      · exact le_rfl
    have hpos : 0 < f x := by
      simpa [f, agrees, hmerge] using mul_pos (positive x hx) (positive y hy)
    linarith
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset Site)) (n := 6) (by simp)
  have hle : (support p).card ≤ 729 := by
    have hle' := Finset.card_le_card_of_injOn
      (s := support p) (t := (Finset.univ : Finset (t → Fin 3)))
      (fun x j => x j) (fun _ _ => Finset.mem_univ _) (by
        intro x hx y hy he
        exact injectiveOnSix t ht hx hy (fun j hj => congrFun he ⟨j, hj⟩))
    simpa [Fintype.card_fun, Fintype.card_coe, ht] using hle'
  have hc : (support p).card = 729 := (support_size hp hnonneg).resolve_right (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (support p).card by omega)
  let i : Site := 0
  obtain ⟨y, hy, hxy, hcount⟩ :=
    exists_distance_five hp hnonneg i (probability_eq_of_support_card hp hnonneg hc hx)
  let a := insert i (matchingSites i x y)
  have hnot : i ∉ matchingSites i x y := by simp [matchingSites, otherSites]
  have hac : a.card = 6 := by simp [a, Finset.card_insert_of_not_mem hnot, hcount]
  have hagrees : agrees a x y := by
    apply (agrees_insert_iff _ _ _ _).mpr
    exact ⟨hxy, fun j hj => (Finset.mem_filter.mp hj).2⟩
  have he := injectiveOnSix a hac hx hy hagrees
  subst y
  have hmatching : (matchingSites i x x).card = 10 := by simp [matchingSites, card_otherSites]
  omega


/-- Multiplying the coefficient array by a unit scalar preserves each marginal. -/
theorem marginalEntry_mul_unit (u : ℂ) (hu : Complex.normSq u = 1)
    (psi : Word → ℂ) (s : Finset Site) (x z : Word) :
    marginalEntry (fun y => u * psi y) s x z = marginalEntry psi s x z := by
  have hunit : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu, Complex.ofReal_one]
  unfold marginalEntry
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : agrees s x y
  · simp only [if_pos hy, star_mul]
    calc
      _ = (u * star u) *
          (psi y * star (psi (fun j => if j ∈ s then z j else y j))) := by ring
      _ = _ := by rw [hunit, one_mul]
  · simp [hy]

/-- Nonnegative amplitudes remain excluded after multiplication by a global phase. -/
theorem no_ame_nonnegative_up_to_phase (u : ℂ) (hu : Complex.normSq u = 1)
    {psi : Word → ℝ} (hpsi : ∀ x, 0 ≤ psi x) :
    ¬ IsAME (fun x => u * (psi x : ℂ)) := by
  intro h
  apply no_ame_nonnegative hpsi
  intro s hs x z
  simpa only [marginalEntry_mul_unit u hu] using h s hs x z

/-- The cancellation criterion for three equal-magnitude nonzero summands,
written as equations for the two quotients relative to the first summand. -/
theorem unit_triple_cancel_iff (a b c : ℂ)
    (ha : Complex.normSq a = 1) (hb : Complex.normSq b = 1) (hc : Complex.normSq c = 1) :
    a + b + c = 0 ↔
      (b / a) ^ 2 + b / a + 1 = 0 ∧
      (c / a) ^ 2 + c / a + 1 = 0 ∧ b / a ≠ c / a := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  let z := b / a
  let w := c / a
  have hzn : Complex.normSq z = 1 := by simp [z, Complex.normSq_div, ha, hb]
  have hwn : Complex.normSq w = 1 := by simp [w, Complex.normSq_div, ha, hc]
  have hn : a + b + c = 0 ↔ 1 + z + w = 0 := by
    have he : 1 + z + w = (a + b + c) / a := by
      simp [z, w, add_div, ha0]
    rw [he, div_eq_zero_iff]
    simp [ha0]
  rw [hn]
  change 1 + z + w = 0 ↔ z ^ 2 + z + 1 = 0 ∧ w ^ 2 + w + 1 = 0 ∧ z ≠ w
  constructor
  · intro h
    have hw : w = -(z + 1) := by
      apply eq_neg_of_add_eq_zero_left
      simpa [add_comm, add_left_comm, add_assoc] using h
    have hzr : z.re = -(1 / 2 : ℝ) := by
      rw [hw, Complex.normSq_neg, Complex.normSq_add] at hwn
      simp [hzn] at hwn
      linarith
    have hzsq : z.re * z.re + z.im * z.im = 1 := hzn
    have hz : z ^ 2 + z + 1 = 0 := by
      apply Complex.ext
      · simp [pow_two, Complex.mul_re, Complex.add_re, hzr]
        rw [hzr] at hzsq
        linarith
      · simp [pow_two, Complex.mul_im, Complex.add_im, hzr]
        ring
    refine ⟨hz, ?_, ?_⟩
    · rw [hw]
      calc
        (-(z + 1)) ^ 2 + -(z + 1) + 1 = z ^ 2 + z + 1 := by ring
        _ = 0 := hz
    · intro he
      have htw : 1 + z + z = 0 := he.symm ▸ h
      have hre := congrArg Complex.im htw
      simp [Complex.add_im] at hre
      have hzi : z.im = 0 := by linarith
      rw [hzr, hzi] at hzsq
      norm_num at hzsq
  · rintro ⟨hz, hw, hne⟩
    have hp : (z - w) * (1 + z + w) = 0 := by
      calc
        _ = (z ^ 2 + z + 1) - (w ^ 2 + w + 1) := by ring
        _ = 0 := by simp [hz, hw]
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)

/-- Replace the entries of the third word on the sites specified by the first argument. -/
def replaceSites (s : Finset Site) (x y : Word) : Word :=
  fun j => if j ∈ s then x j else y j

/-- Code-supported coefficient array with unit phases on its 729 possible support words. -/
def flatState (g : Finset Word) (z : Word → ℂ) : Word → ℂ :=
  fun x => if x ∈ g then z x / 27 else 0

/-- The words of the first row whose complementary outcomes also occur in the second row. -/
def rowOverlap (g : Finset Word) (s : Finset Site) (x y : Word) : Finset Word :=
  g.filter (fun w => agrees s x w ∧ replaceSites s y w ∈ g)

/-- The only closure property of linear codes needed for the phase reduction. -/
def AffineClosed (g : Finset Word) : Prop :=
  ∀ a ∈ g, ∀ b ∈ g, ∀ c ∈ g, (fun j => a j - b j + c j) ∈ g

private theorem rowOverlap_eq_row {g : Finset Word} (hg : AffineClosed g)
    {s : Finset Site} {x y : Word} (h : (rowOverlap g s x y).Nonempty) :
    rowOverlap g s x y = g.filter (agrees s x) := by
  obtain ⟨a, ha⟩ := h
  have ha' : a ∈ g ∧ (agrees s x a ∧ replaceSites s y a ∈ g) := Finset.mem_filter.mp ha
  ext b
  simp only [rowOverlap, Finset.mem_filter]
  constructor
  · rintro ⟨hb, he, _⟩
    exact ⟨hb, he⟩
  · rintro ⟨hb, he⟩
    refine ⟨hb, he, ?_⟩
    have hs : replaceSites s y b = fun j => replaceSites s y a j - a j + b j := by
      funext j
      by_cases hj : j ∈ s
      · have hab : a j = b j := (ha'.2.1 j hj).symm.trans (he j hj)
        simp [replaceSites, hj, hab]
      · simp [replaceSites, hj]
    rw [hs]
    exact hg (replaceSites s y a) ha'.2.2 a ha'.1 b hb

/-- A summand of the unscaled row inner product. -/
def phaseTerm (z : Word → ℂ) (s : Finset Site) (y a : Word) : ℂ :=
  z a * star (z (replaceSites s y a))

private theorem norm_phaseTerm {g : Finset Word} {z : Word → ℂ}
    (hz : ∀ w ∈ g, Complex.normSq (z w) = 1)
    {s : Finset Site} {x y a : Word} (ha : a ∈ rowOverlap g s x y) :
    Complex.normSq (phaseTerm z s y a) = 1 := by
  have ha' : a ∈ g ∧ (agrees s x a ∧ replaceSites s y a ∈ g) := Finset.mem_filter.mp ha
  simp [phaseTerm, Complex.normSq_mul, Complex.star_def, hz _ ha'.1, hz _ ha'.2.2]

private theorem flat_marginalEntry (g : Finset Word) (z : Word → ℂ)
    (s : Finset Site) (x y : Word) :
    marginalEntry (flatState g z) s x y =
      (∑ a ∈ rowOverlap g s x y, phaseTerm z s y a) / 729 := by
  have ho : rowOverlap g s x y = (Finset.univ : Finset Word).filter
      (fun a => a ∈ g ∧ (agrees s x a ∧ replaceSites s y a ∈ g)) := by
    ext
    simp [rowOverlap]
  rw [div_eq_mul_inv, Finset.sum_mul, ho, Finset.sum_filter]
  unfold marginalEntry
  apply Finset.sum_congr rfl
  intro a _
  change (if agrees s x a then flatState g z a * star (flatState g z (replaceSites s y a))
    else 0) = _
  by_cases ha : a ∈ g <;> by_cases hb : agrees s x a <;>
    by_cases hc : replaceSites s y a ∈ g
  all_goals simp [flatState, phaseTerm, ha, hb, hc, Complex.star_def, map_div₀]
  ring

/-- The two quotients relative to a nonzero first term are distinct primitive cube roots. -/
def CubeRootTriple (a b c : ℂ) : Prop :=
  (b / a) ^ 2 + b / a + 1 = 0 ∧
  (c / a) ^ 2 + c / a + 1 = 0 ∧ b / a ≠ c / a

/-- The off-diagonal equations for a flat code-supported state are exactly the
three-term phase constraints on the overlapping column triples. -/
theorem flat_offdiag_iff {g : Finset Word} {z : Word → ℂ}
    (hg : AffineClosed g) (hz : ∀ w ∈ g, Complex.normSq (z w) = 1)
    {s : Finset Site} {x y : Word} (hrow : (g.filter (agrees s x)).card = 3) :
    marginalEntry (flatState g z) s x y = 0 ↔
      ∀ a b c : Word, a ≠ b → a ≠ c → b ≠ c → rowOverlap g s x y = {a, b, c} →
        CubeRootTriple (phaseTerm z s y a) (phaseTerm z s y b) (phaseTerm z s y c) := by
  have reduce (a b c : Word) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hset : rowOverlap g s x y = {a, b, c}) :
      marginalEntry (flatState g z) s x y = 0 ↔
        CubeRootTriple (phaseTerm z s y a) (phaseTerm z s y b) (phaseTerm z s y c) := by
    have ha : a ∈ rowOverlap g s x y := by simp [hset]
    have hb : b ∈ rowOverlap g s x y := by simp [hset]
    have hc : c ∈ rowOverlap g s x y := by simp [hset]
    rw [flat_marginalEntry, hset, div_eq_zero_iff]
    simp only [OfNat.ofNat_ne_zero, or_false]
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc])]
    simp only [Finset.sum_singleton, ← add_assoc]
    exact unit_triple_cancel_iff _ _ _ (norm_phaseTerm hz ha) (norm_phaseTerm hz hb)
      (norm_phaseTerm hz hc)
  constructor
  · intro h a b c hab hac hbc hset
    exact (reduce a b c hab hac hbc hset).mp h
  · intro h
    by_cases hnonempty : (rowOverlap g s x y).Nonempty
    · have hcard : (rowOverlap g s x y).card = 3 := by rw [rowOverlap_eq_row hg hnonempty, hrow]
      obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
      exact (reduce a b c hab hac hbc hset).mpr (h a b c hab hac hbc hset)
    · rw [Finset.not_nonempty_iff_eq_empty] at hnonempty
      simp [flat_marginalEntry, hnonempty]

private theorem flat_diag {g : Finset Word} {z : Word → ℂ}
    (hz : ∀ w ∈ g, Complex.normSq (z w) = 1)
    {s : Finset Site} {x y : Word} (hrow : (g.filter (agrees s x)).card = 3)
    (hxy : agrees s x y) : marginalEntry (flatState g z) s x y = 1 / 243 := by
  have replace_eq {a : Word} (ha : agrees s x a) : replaceSites s y a = a := by
    funext j
    by_cases hj : j ∈ s
    · have he := (hxy j hj).symm.trans (ha j hj)
      simp [replaceSites, hj, he]
    · simp [replaceSites, hj]
  have hover : rowOverlap g s x y = g.filter (agrees s x) := by
    ext a
    simp only [rowOverlap, Finset.mem_filter]
    constructor
    · rintro ⟨ha, he, _⟩
      exact ⟨ha, he⟩
    · rintro ⟨ha, he⟩
      exact ⟨ha, he, by rw [replace_eq he]; exact ha⟩
  have hsum : (∑ a ∈ g.filter (agrees s x), phaseTerm z s y a) =
      ∑ _a ∈ g.filter (agrees s x), (1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hm := Finset.mem_filter.mp ha
    rw [phaseTerm, replace_eq hm.2, Complex.star_def, Complex.mul_conj,
      hz _ hm.1, Complex.ofReal_one]
  rw [flat_marginalEntry, hover, hsum, Finset.sum_const, hrow]
  norm_num

/-- Criterion for a maximally mixed marginal on a five-site cut of a flat
ternary code state, given the three-word row counts of that cut. -/
theorem flat_five_cut_iff {g : Finset Word} {z : Word → ℂ}
    (hg : AffineClosed g) (hz : ∀ w ∈ g, Complex.normSq (z w) = 1)
    {s : Finset Site} (hrows : ∀ x : Word, (g.filter (agrees s x)).card = 3) :
    (∀ x y : Word,
      marginalEntry (flatState g z) s x y = if agrees s x y then 1 / 243 else 0) ↔
      ∀ x y : Word, ¬ agrees s x y →
        ∀ a b c : Word, a ≠ b → a ≠ c → b ≠ c → rowOverlap g s x y = {a, b, c} →
          CubeRootTriple (phaseTerm z s y a) (phaseTerm z s y b) (phaseTerm z s y c) := by
  constructor
  · intro h x y hxy
    exact (flat_offdiag_iff hg hz (hrows x)).mp (by simpa [hxy] using h x y)
  · intro h x y
    by_cases hxy : agrees s x y
    · simpa [hxy] using flat_diag hz (hrows x) hxy
    · simpa [hxy] using (flat_offdiag_iff hg hz (hrows x)).mpr (h x y hxy)

/-- At the boundary every five-site row has exactly three support words. -/
theorem boundary_row_card {p : Word → ℝ} (hp : UniformMarginals p)
    (hnonneg : ∀ x, 0 ≤ p x) (hcard : (support p).card = 729)
    (s : Finset Site) (hs : s.card = 5) (x : Word) : (fiber p s x).card = 3 := by
  have hm := hp s (by omega) x
  rw [hs] at hm
  have htotal := sum_fiber_eq_mass hnonneg s x
  rw [hm] at htotal
  have hsum : (∑ y ∈ fiber p s x, p y) = ∑ _y ∈ fiber p s x, (1 / 729 : ℝ) := by
    apply Finset.sum_congr rfl
    intro y hy
    exact probability_eq_of_support_card hp hnonneg hcard (Finset.mem_filter.mp hy).1
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at htotal
  have he : ((fiber p s x).card : ℝ) = 3 := by
    norm_num at htotal
    linarith
  exact_mod_cast he

/-- A flat code state with real phases cannot have a zero off-diagonal
entry when its two rows have a shared column. -/
theorem flat_real_offdiag_ne_zero {g : Finset Word} {z : Word → ℝ}
    (hg : AffineClosed g) (hz : ∀ w ∈ g, Complex.normSq (z w : ℂ) = 1)
    {s : Finset Site} {x y : Word} (hrow : (g.filter (agrees s x)).card = 3)
    (hover : (rowOverlap g s x y).Nonempty) :
    marginalEntry (flatState g (fun w => (z w : ℂ))) s x y ≠ 0 := by
  intro h
  have hcard : (rowOverlap g s x y).card = 3 := by rw [rowOverlap_eq_row hg hover, hrow]
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
  have ht := (flat_offdiag_iff hg hz hrow).mp h a b c hab hac hbc hset
  have hroot := ht.1
  let q : ℝ := (z b * z (replaceSites s y b)) / (z a * z (replaceSites s y a))
  have he : ((q ^ 2 + q + 1 : ℝ) : ℂ) = 0 := by
    simpa only [q, phaseTerm, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one] using hroot
  have hr : q ^ 2 + q + 1 = 0 := by exact_mod_cast he
  nlinarith [sq_nonneg (q + 1 / 2)]

/-- An AME state at the 729-word boundary with affine-closed support must have
genuinely complex phases in that basis. -/
theorem no_ame_real_of_flat_affine_support {psi : Word → ℝ}
    (hcard : (support (fun x => Complex.normSq (psi x : ℂ))).card = 729)
    (hclosed : AffineClosed (support (fun x => Complex.normSq (psi x : ℂ)))) :
    ¬ IsAME (fun x => (psi x : ℂ)) := by
  intro h
  let ψ : Word → ℂ := fun x => (psi x : ℂ)
  let p : Word → ℝ := Complex.normSq ∘ ψ
  let g := support p
  let z : Word → ℝ := fun x => 27 * psi x
  have hp : UniformMarginals p := uniform_of_ame h
  have hp0 : ∀ x, 0 ≤ p x := fun _ => Complex.normSq_nonneg _
  have hz : ∀ w ∈ g, Complex.normSq (z w : ℂ) = 1 := by
    intro w hw
    have hnorm : Complex.normSq (ψ w) = 1 / 729 :=
      probability_eq_of_support_card hp hp0 hcard hw
    change Complex.normSq ((27 * psi w : ℝ) : ℂ) = 1
    rw [Complex.ofReal_mul, Complex.normSq_mul]
    change Complex.normSq ((27 : ℝ) : ℂ) * Complex.normSq (ψ w) = 1
    rw [hnorm]
    norm_num
  have hstate : flatState g (fun w => (z w : ℂ)) = ψ := by
    funext w
    by_cases hw : w ∈ g
    · simp [flatState, hw, z, ψ, Complex.ofReal_mul]
    · have hnot : ¬ 0 < p w := fun hpos => hw (mem_support.mpr hpos)
      have hzero : Complex.normSq (ψ w) = 0 := le_antisymm (le_of_not_gt hnot) (hp0 w)
      simp [flatState, hw, Complex.normSq_eq_zero.mp hzero]
  have hcg : g.card = 729 := hcard
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < g.card by omega)
  let i : Site := 0
  obtain ⟨y, hy, hxy, hcount⟩ :=
    exists_distance_five hp hp0 i (probability_eq_of_support_card hp hp0 hcard hx)
  let t := insert i (matchingSites i x y)
  let s := (Finset.univ : Finset Site) \ t
  have hi : i ∉ matchingSites i x y := by simp [matchingSites, otherSites]
  have ht : t.card = 6 := by simp [t, Finset.card_insert_of_not_mem hi, hcount]
  have hs : s.card = 5 := by simp [s, Finset.card_sdiff (Finset.subset_univ t), ht]
  have hts : agrees t x y := by
    apply (agrees_insert_iff _ _ _ _).mpr
    exact ⟨hxy, fun j hj => (Finset.mem_filter.mp hj).2⟩
  have hne : x ≠ y := by
    intro he
    subst y
    have hm : (matchingSites i x x).card = 10 := by simp [matchingSites, card_otherSites]
    omega
  have hoff : ¬ agrees s x y := by
    intro he
    apply hne
    funext j
    by_cases hj : j ∈ t
    · exact hts j hj
    · exact he j (by simp [s, hj])
  have hreplace : replaceSites s y x = y := by
    funext j
    by_cases hj : j ∈ t
    · simpa [replaceSites, s, hj] using hts j hj
    · simp [replaceSites, s, hj]
  have hover : (rowOverlap g s x y).Nonempty := by
    refine ⟨x, ?_⟩
    exact Finset.mem_filter.mpr ⟨hx, fun _ _ => rfl, by rw [hreplace]; exact hy⟩
  have hrow : (g.filter (agrees s x)).card = 3 := boundary_row_card hp hp0 hcard s hs x
  have hzero := h s (by omega) x y
  rw [if_neg hoff] at hzero
  apply flat_real_offdiag_ne_zero hclosed hz hrow hover
  change marginalEntry (flatState g (fun w => (z w : ℂ))) s x y = 0
  rw [hstate]
  exact hzero

private theorem ternary_perm_affine (e : Fin 3 ≃ Fin 3) (a b c : Fin 3) :
    e (a - b + c) = e a - e b + e c := by
  by_cases hab : a = b
  · simp [hab]
  by_cases hbc : b = c
  · simp [hbc]
  by_cases hac : a = c
  · subst c
    have third : ∀ u v : Fin 3, u ≠ v → u - v + u ≠ u ∧ u - v + u ≠ v := by decide
    have unique : ∀ u v m n : Fin 3, u ≠ v →
        m ≠ u → m ≠ v → n ≠ u → n ≠ v → m = n := by decide
    have h1 := third a b hab
    have h2 := third (e a) (e b) (fun he => hab (e.injective he))
    exact unique _ _ _ _ (fun he => hab (e.injective he))
      (fun he => h1.1 (e.injective he)) (fun he => h1.2 (e.injective he)) h2.1 h2.2
  · have allDifferent : ∀ u v w : Fin 3, u ≠ v → v ≠ w → u ≠ w → u - v + w = v := by decide
    rw [allDifferent a b c hab hbc hac,
      allDifferent (e a) (e b) (e c) (fun h => hab (e.injective h))
        (fun h => hbc (e.injective h)) (fun h => hac (e.injective h))]

/-- Relabeling ternary symbols and sites preserves affine closure. -/
theorem affineClosed_of_codeEquivalent {a b : Finset Word}
    (heq : CodeEquivalent a b) (hclosed : AffineClosed b) : AffineClosed a := by
  obtain ⟨sites, symbols, he⟩ := heq
  intro x hx y hy z hz
  let permute (w : Word) : Word := fun j => symbols j (w (sites j))
  have ht : permute (fun j => x j - y j + z j) =
      fun j => permute x j - permute y j + permute z j := by
    funext j
    exact ternary_perm_affine (symbols j) (x (sites j)) (y (sites j)) (z (sites j))
  apply (he _).mpr
  change permute (fun j => x j - y j + z j) ∈ b
  rw [ht]
  exact hclosed _ ((he _).mp hx) _ ((he _).mp hy) _ ((he _).mp hz)

/-- Once Golay uniqueness and affinity are supplied, real amplitudes at the
729-word boundary are excluded in any ternary labeling. -/
theorem no_ame_real_boundary_of_uniqueness {golay : Finset Word}
    (uniqueness : ∀ a : Finset Word, a.card = 729 →
      (∀ x ∈ a, ∀ y ∈ a, x ≠ y →
        5 ≤ ((Finset.univ : Finset Site).filter (fun j => x j ≠ y j)).card) →
      CodeEquivalent a golay)
    (hgolay : AffineClosed golay) {psi : Word → ℝ}
    (hcard : (support (fun x => Complex.normSq (psi x : ℂ))).card = 729) :
    ¬ IsAME (fun x => (psi x : ℂ)) := by
  intro h
  have he := golay_support_of_uniqueness uniqueness h hcard
  exact no_ame_real_of_flat_affine_support hcard (affineClosed_of_codeEquivalent he hgolay) h

end

end Ame11_3
