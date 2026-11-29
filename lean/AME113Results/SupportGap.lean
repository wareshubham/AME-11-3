import AME113.Support
import Mathlib.Tactic.IntervalCases

/-! Integral small marginals force a support gap for a five-wise uniform ternary distribution. -/

namespace AME113Results

open scoped BigOperators
open Finset OpenQuantumProblem35

abbrev Word := Config 11 3
abbrev Sites := Finset (Fin 11)

/-- Fill coordinates outside the selected sites with zero. -/
def mask (T : Sites) (x : Word) : Word :=
  fun i => if i ∈ T then x i else 0

private lemma mask_comp {T S : Sites} (h : T ⊆ S) (x : Word) :
    mask T (mask S x) = mask T x := by
  funext i
  by_cases hi : i ∈ T
  · simp [mask, hi, h hi]
  · simp [mask, hi]

private lemma mask_eq_iff (T : Sites) (x y : Word) :
    mask T x = mask T y ↔ ∀ i ∈ T, x i = y i := by
  constructor
  · intro h i hi
    simpa [mask, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ T
    · simpa [mask, hi] using h i hi
    · simp [mask, hi]

/-- The sum of an array at an outcome on the selected sites, encoded with zeros elsewhere. -/
noncomputable def marginal (a : Word → ℝ) (T : Sites) (x : Word) : ℝ :=
  ∑ y : Word, if mask T y = x then a y else 0

private def Integral (r : ℝ) : Prop :=
  ∃ m : ℤ, (m : ℝ) = r

private lemma integral_zero : Integral 0 := ⟨0, by simp⟩

private lemma integral_sub {x y : ℝ} (hx : Integral x) (hy : Integral y) : Integral (x-y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m - n, by push_cast; rfl⟩

private lemma integral_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h : ∀ i ∈ s, Integral (a i)) : Integral (∑ i ∈ s, a i) := by
  classical
  choose m hm using h
  let v : ι → ℤ := fun i => if hi : i ∈ s then m i hi else 0
  refine ⟨∑ i ∈ s, v i, ?_⟩
  push_cast
  exact Finset.sum_congr rfl fun i hi => by simpa [v, hi] using hm i hi

private lemma integral_ge_one {r : ℝ} (h : Integral r) (hp : 0 < r) : 1 ≤ r := by
  obtain ⟨m, rfl⟩ := h
  exact_mod_cast (show (1 : ℤ) ≤ m by exact Int.add_one_le_iff.mpr (by exact_mod_cast hp : 0 < m))

private lemma not_integral_of_between {r : ℝ} (h₀ : 0 < r) (h₁ : r < 1) : ¬ Integral r :=
  fun h => (not_le_of_gt h₁) (integral_ge_one h h₀)

private lemma marginal_comp (a : Word → ℝ) {T S : Sites} (hTS : T ⊆ S) (x : Word) :
    ∑ z ∈ univ.filter (fun z => mask T z = x), marginal a S z = marginal a T x := by
  classical
  simp only [marginal, sum_filter]
  calc
    _ = ∑ z : Word, ∑ y : Word, if mask T z = x ∧ mask S y = z then a y else 0 := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : mask T z = x <;> simp [hz]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : mask T y = x
      · have he : ∀ z, mask T z = x ∧ mask S y = z ↔ z = mask S y := by
          intro z
          constructor
          · exact fun hz => hz.2.symm
          · rintro rfl
            exact ⟨by rwa [mask_comp hTS], rfl⟩
        simp [he, hy]
      · have he : ∀ z, ¬ (mask T z = x ∧ mask S y = z) := by
          rintro z ⟨hz, rfl⟩
          exact hy ((mask_comp hTS y).symm.trans hz)
        simp [he, hy]

private lemma marginal_nonneg {a : Word → ℝ} (ha : ∀ x, 0 ≤ a x) (S : Sites) (x : Word) :
    0 ≤ marginal a S x := by
  classical
  unfold marginal
  exact sum_nonneg fun y _ => by split_ifs <;> simp [ha]

private lemma marginal_positive_of_nonintegral {a : Word → ℝ} (ha : ∀ x, 0 ≤ a x)
    {S : Sites} {x : Word} (hx : ¬ Integral (marginal a S x)) : 0 < marginal a S x := by
  apply lt_of_le_of_ne (marginal_nonneg ha S x)
  intro he
  exact hx (he ▸ integral_zero)

private lemma marginal_canonical {a : Word → ℝ} {S : Sites} {x : Word}
    (hx : ¬ Integral (marginal a S x)) : mask S x = x := by
  classical
  by_contra hn
  apply hx
  have hzero : marginal a S x = 0 := by
    unfold marginal
    apply sum_eq_zero
    intro y _
    rw [if_neg]
    intro he
    exact hn (he ▸ mask_comp (Subset.rfl : S ⊆ S) y)
  exact hzero ▸ integral_zero

private lemma marginal_total (a : Word → ℝ) (T : Sites) :
    ∑ z : Word, marginal a T z = ∑ z : Word, a z := by
  classical
  unfold marginal
  rw [sum_comm]
  simp

private lemma marginal_univ (a : Word → ℝ) (x : Word) : marginal a univ x = a x := by
  classical
  have hmask (y : Word) : mask univ y = y := by
    funext i
    simp [mask]
  simp [marginal, hmask]

private noncomputable def fractionalOutcomes (a : Word → ℝ) (S : Sites) : Finset Word := by
  classical
  exact univ.filter fun x => ¬ Integral (marginal a S x)

private lemma mem_fractional {a : Word → ℝ} {S : Sites} {x : Word} :
    x ∈ fractionalOutcomes a S ↔ ¬ Integral (marginal a S x) := by
  classical
  simp [fractionalOutcomes]

private lemma fractional_neighbor (a : Word → ℝ) {S : Sites}
    (hsmall : ∀ T : Sites, T.card < S.card → ∀ x, Integral (marginal a T x))
    {x : Word} (hx : x ∈ fractionalOutcomes a S) {i : Fin 11} (hi : i ∈ S) :
    ∃ y ∈ fractionalOutcomes a S, y ≠ x ∧ mask (S.erase i) y = mask (S.erase i) x := by
  classical
  let T := S.erase i
  let F : Finset Word := univ.filter fun z => mask T z = mask T x
  have hxF : x ∈ F := by simp [F]
  have hxnon : ¬ Integral (marginal a S x) := mem_fractional.mp hx
  by_contra hn
  push Not at hn
  have hrest : Integral (∑ y ∈ F.erase x, marginal a S y) := by
    apply integral_sum
    intro y hy
    by_contra hy'
    have hyH : y ∈ fractionalOutcomes a S := mem_fractional.mpr hy'
    exact hn y hyH (ne_of_mem_erase hy) ((mem_filter.mp (mem_of_mem_erase hy)).2)
  have htot : Integral (∑ y ∈ F, marginal a S y) := by
    rw [show (∑ y ∈ F, marginal a S y) = marginal a T (mask T x) from
      marginal_comp a (erase_subset _ _) _]
    exact hsmall T (card_erase_lt_of_mem hi) _
  apply hxnon
  convert integral_sub htot hrest using 1
  rw [← sum_erase_add _ _ hxF]
  ring

private lemma erased_neighbors_differ {S : Sites} {i : Fin 11} {x y : Word}
    (hx : mask S x = x) (hy : mask S y = y) (hyx : y ≠ x)
    (hrest : mask (S.erase i) y = mask (S.erase i) x) : y i ≠ x i := by
  intro he
  apply hyx
  rw [← hy, ← hx]
  apply (mask_eq_iff _ _ _).2
  intro j hj
  by_cases hji : j = i
  · simpa [hji] using he
  · exact (mask_eq_iff _ _ _).1 hrest j (mem_erase.mpr ⟨hji, hj⟩)

private lemma projection_doubles (a : Word → ℝ) {S : Sites}
    (hsmall : ∀ T : Sites, T.card < S.card → ∀ x, Integral (marginal a T x))
    {T : Sites} (hTS : T ⊆ S) {i : Fin 11} (hiS : i ∈ S) (hiT : i ∉ T) :
    2 * ((fractionalOutcomes a S).image (mask T)).card ≤
      ((fractionalOutcomes a S).image (mask (insert i T))).card := by
  classical
  let H := fractionalOutcomes a S
  let U := H.image (mask T)
  let V := H.image (mask (insert i T))
  have hf (z : Word) (hz : z ∈ V) : mask T z ∈ U := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    rw [mask_comp (subset_insert _ _)]
    exact mem_image_of_mem _ hx
  have hfiber (u : Word) (hu : u ∈ U) : 2 ≤ (V.filter (fun z => mask T z = u)).card := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, hyx, hrest⟩ := fractional_neighbor a hsmall hx hiS
    have hcoord := erased_neighbors_differ
      (marginal_canonical (mem_fractional.mp hx)) (marginal_canonical (mem_fractional.mp hy)) hyx hrest
    have hyt : mask T y = mask T x := (mask_eq_iff _ _ _).2 fun j hj =>
      (mask_eq_iff _ _ _).1 hrest j (mem_erase.mpr ⟨fun he => hiT (he ▸ hj), hTS hj⟩)
    have hxV : mask (insert i T) x ∈ V.filter (fun z => mask T z = mask T x) :=
      mem_filter.mpr ⟨mem_image_of_mem _ hx, mask_comp (subset_insert _ _) _⟩
    have hyV : mask (insert i T) y ∈ V.filter (fun z => mask T z = mask T x) :=
      mem_filter.mpr ⟨mem_image_of_mem _ hy, (mask_comp (subset_insert _ _) _).trans hyt⟩
    have hne : mask (insert i T) y ≠ mask (insert i T) x :=
      fun h => hcoord ((mask_eq_iff _ _ _).1 h i (mem_insert_self _ _))
    exact Finset.one_lt_card.mpr ⟨_, hyV, _, hxV, hne⟩
  calc
    2 * U.card = ∑ _u ∈ U, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ u ∈ U, (V.filter (fun z => mask T z = u)).card :=
      sum_le_sum hfiber
    _ = V.card := by
      simp only [card_eq_sum_ones]
      exact sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ))

private lemma projection_card_lower (a : Word → ℝ) {S : Sites}
    (hsmall : ∀ T : Sites, T.card < S.card → ∀ x, Integral (marginal a T x))
    (hne : (fractionalOutcomes a S).Nonempty) (T : Sites) (hTS : T ⊆ S) :
    2 ^ T.card ≤ ((fractionalOutcomes a S).image (mask T)).card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simpa using card_pos.mpr (hne.image (mask ∅))
  | insert i T hi ih =>
    rw [card_insert_of_notMem hi, pow_succ, mul_comm]
    exact (Nat.mul_le_mul_left _ (ih ((subset_insert _ _).trans hTS))).trans
      (projection_doubles a hsmall ((subset_insert _ _).trans hTS) (hTS (mem_insert_self _ _)) hi)

private theorem deficit_lower (a : Word → ℝ) (ha : ∀ x, 0 ≤ a x)
    {S : Sites} (hS : S.Nonempty)
    (hsmall : ∀ T : Sites, T.card < S.card → ∀ x, Integral (marginal a T x))
    (hne : (fractionalOutcomes a S).Nonempty) :
    (2 : ℝ) ^ (S.card - 1) ≤ ∑ x : Word, a x := by
  classical
  obtain ⟨i, hi⟩ := hS
  let T := S.erase i
  let U := (fractionalOutcomes a S).image (mask T)
  have hcnt := projection_card_lower a hsmall hne T (erase_subset i S)
  have hu (u : Word) (hu : u ∈ U) : 1 ≤ marginal a T u := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    apply integral_ge_one (hsmall T (card_erase_lt_of_mem hi) _)
    rw [← marginal_comp a (erase_subset i S)]
    exact sum_pos' (fun y _ => marginal_nonneg ha S y)
      ⟨z, by simp [T], marginal_positive_of_nonintegral ha (mem_fractional.mp hz)⟩
  rw [← card_erase_of_mem hi]
  calc
    (2 : ℝ) ^ T.card ≤ (U.card : ℝ) := by exact_mod_cast hcnt
    _ = ∑ _u ∈ U, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ U, marginal a T u := sum_le_sum hu
    _ ≤ ∑ u : Word, marginal a T u :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => marginal_nonneg ha T y
    _ = ∑ x : Word, a x := marginal_total a T

/-- A nonnegative array with integral marginals through five sites has total mass
at least 32 as soon as one of its entries is nonintegral. -/
theorem integral_marginal_deficit_bound (a : Word → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hsmall : ∀ T : Sites, T.card ≤ 5 → ∀ x, ∃ m : ℤ, (m : ℝ) = marginal a T x)
    (hfraction : ∃ x, ¬ ∃ m : ℤ, (m : ℝ) = a x) :
    32 ≤ ∑ x : Word, a x := by
  classical
  obtain ⟨x, hx⟩ := hfraction
  have hex : ∃ n : ℕ, ∃ S : Sites, S.card = n ∧
      ∃ x, ¬ Integral (marginal a S x) :=
    ⟨univ.card, univ, rfl, x, by simpa [marginal_univ, Integral] using hx⟩
  obtain ⟨S, hc, y, hy⟩ := Nat.find_spec hex
  have h6 : 6 ≤ S.card := by
    by_contra h
    exact hy (hsmall S (by omega) y)
  have hmin : ∀ T : Sites, T.card < S.card → ∀ z, Integral (marginal a T z) := by
    intro T hT z
    by_contra hn
    exact (Nat.find_min hex (hc ▸ hT)) ⟨T, rfl, z, hn⟩
  have hbound := deficit_lower a ha (card_pos.mp (by omega : 0 < S.card)) hmin
    (show (fractionalOutcomes a S).Nonempty from ⟨y, mem_fractional.mpr hy⟩)
  have hpow : (32 : ℝ) ≤ 2 ^ (S.card - 1) := by
    calc
      (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (S.card - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact hpow.trans hbound

/-- The shortfall from one unit of normalized mass at a positive amplitude. -/
noncomputable def probabilityDeficit (ψ : StateVector 11 3) (x : Word) : ℝ :=
  (if ψ x ≠ 0 then 1 else 0) - 729 * ‖ψ x‖ ^ 2

private lemma deficit_range {ψ : StateVector 11 3} (hψ : IsAME ψ) (x : Word) :
    0 ≤ probabilityDeficit ψ x ∧ probabilityDeficit ψ x < 1 := by
  classical
  by_cases hx : ψ x = 0
  · simp [probabilityDeficit, hx]
  · have hle := AME113.normSq_le hψ x
    have hpos : 0 < ‖ψ x‖ := norm_pos_iff.mpr hx
    simp only [probabilityDeficit, hx, ne_eq, not_false_eq_true, if_true]
    constructor <;> nlinarith [sq_pos_of_pos hpos]

private lemma deficit_total {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    ∑ x : Word, probabilityDeficit ψ x = ((AME113.supp ψ).card : ℝ) - 729 := by
  classical
  unfold probabilityDeficit
  rw [sum_sub_distrib, ← mul_sum, AME113.sum_normSq_eq_one hψ, mul_one]
  rw [← sum_filter]
  simp [AME113.supp]

private lemma deficit_marginal_integral {ψ : StateVector 11 3} (hψ : IsAME ψ) (T : Sites)
    (hT : T.card ≤ 5) (x : Word) : Integral (marginal (probabilityDeficit ψ) T x) := by
  classical
  by_cases hx : mask T x = x
  · have hfilter : ∀ y : Word, mask T y = x ↔ ∀ j ∈ T, y j = x j := by
      intro y
      calc
        mask T y = x ↔ mask T y = mask T x := by rw [hx]
        _ ↔ _ := mask_eq_iff T y x
    have hmass : (729 : ℝ) * (1 / 3 : ℝ) ^ T.card = ((3 ^ (6 - T.card) : ℕ) : ℝ) := by
      generalize hn : T.card = n at hT ⊢
      interval_cases n <;> norm_num
    let F : Finset Word := univ.filter fun y => mask T y = x ∧ ψ y ≠ 0
    have hsplit :
        marginal (probabilityDeficit ψ) T x =
          (∑ y ∈ F, (1 : ℝ)) - 729 * ∑ y : Word, if mask T y = x then ‖ψ y‖ ^ 2 else 0 := by
      simp only [marginal, probabilityDeficit, F, sum_filter, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases h₁ : mask T y = x <;> by_cases h₂ : ψ y ≠ 0 <;> simp [h₁, h₂]
    rw [hsplit, show (∑ y ∈ F, (1 : ℝ)) = (F.card : ℝ) by simp]
    simp_rw [hfilter]
    rw [AME113.marginal_eq_of_card_le hψ T hT x, hmass]
    exact ⟨(F.card : ℤ) - (3 ^ (6 - T.card) : ℕ), by push_cast; rfl⟩
  · have hzero : marginal (probabilityDeficit ψ) T x = 0 := by
      unfold marginal
      refine sum_eq_zero fun y _ => if_neg fun h => ?_
      exact hx (h ▸ mask_comp (Subset.rfl : T ⊆ T) y)
    rw [hzero]
    exact integral_zero

/-- Every AME(11,3) has exactly 729 or at least 761 nonzero amplitudes. -/
theorem ame_11_3_support_gap {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    {x : Word | ψ x ≠ 0}.ncard = 729 ∨ 761 ≤ {x : Word | ψ x ≠ 0}.ncard := by
  rw [AME113.ncard_eq_card_supp]
  by_cases hpos : ∃ x, 0 < probabilityDeficit ψ x
  · right
    obtain ⟨x, hx⟩ := hpos
    have h := integral_marginal_deficit_bound (probabilityDeficit ψ)
      (fun y => (deficit_range hψ y).1) (deficit_marginal_integral hψ)
      ⟨x, not_integral_of_between hx (deficit_range hψ x).2⟩
    rw [deficit_total hψ] at h
    exact_mod_cast (show (761 : ℝ) ≤ ((AME113.supp ψ).card : ℝ) by linarith)
  · left
    have hz (x : Word) : probabilityDeficit ψ x = 0 :=
      le_antisymm (le_of_not_gt (fun hp => hpos ⟨x, hp⟩)) (deficit_range hψ x).1
    have h := deficit_total hψ
    simp_rw [hz, sum_const_zero] at h
    exact_mod_cast (show ((AME113.supp ψ).card : ℝ) = (729 : ℝ) by linarith)


private lemma projection_extend (a : Word → ℝ) {S : Sites}
    (hsmall : ∀ T : Sites, T.card < S.card → ∀ x, Integral (marginal a T x))
    (R I : Sites) (hRS : R ⊆ S) (hIS : I ⊆ S) (hd : Disjoint R I) :
    2 ^ I.card * ((fractionalOutcomes a S).image (mask R)).card ≤
      ((fractionalOutcomes a S).image (mask (R ∪ I))).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have hiR : i ∉ R := fun hiR => (Finset.disjoint_left.mp hd) hiR (mem_insert_self _ _)
    have hIS' := (subset_insert i I).trans hIS
    have hd' := hd.mono_right (subset_insert i I)
    have hRU : R ∪ I ⊆ S := union_subset hRS hIS'
    have hni : i ∉ R ∪ I := by simp [hiR, hi]
    have he : R ∪ insert i I = insert i (R ∪ I) := by
      ext j
      simp
    rw [he, card_insert_of_notMem hi, pow_succ, mul_comm (2 ^ I.card) 2, mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih hIS' hd')).trans
      (projection_doubles a hsmall hRU (hIS (mem_insert_self _ _)) hni)

private lemma exists_other_site {S : Sites} (hS : S.card = 6) (i : Fin 11) :
    ∃ j ∈ S, j ≠ i := by
  obtain ⟨j, hj, k, hk, hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
  by_cases hji : j = i
  · exact ⟨k, hk, fun hki => hne (hji.trans hki.symm)⟩
  · exact ⟨j, hj, hji⟩

private lemma projection_integral_unit (a : Word → ℝ) (ha : ∀ x, 0 ≤ a x)
    {S T : Sites} (hTS : T ⊆ S)
    (hint : ∀ x, Integral (marginal a T x)) {u : Word}
    (hu : u ∈ (fractionalOutcomes a S).image (mask T)) : 1 ≤ marginal a T u := by
  classical
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
  apply integral_ge_one (hint _)
  rw [← marginal_comp a hTS]
  exact sum_pos' (fun y _ => marginal_nonneg ha S y)
    ⟨z, by simp, marginal_positive_of_nonintegral ha (mem_fractional.mp hz)⟩

private lemma projection_mass_upper (a : Word → ℝ) (ha : ∀ x, 0 ≤ a x)
    {S T : Sites} (hTS : T ⊆ S) (hint : ∀ x, Integral (marginal a T x)) :
    (((fractionalOutcomes a S).image (mask T)).card : ℝ) ≤ ∑ x : Word, a x := by
  classical
  let U := (fractionalOutcomes a S).image (mask T)
  calc
    (U.card : ℝ) = ∑ _u ∈ U, (1 : ℝ) := by simp
    _ ≤ ∑ u ∈ U, marginal a T u := sum_le_sum fun _ hu =>
      projection_integral_unit a ha hTS hint hu
    _ ≤ ∑ u : Word, marginal a T u :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => marginal_nonneg ha T y
    _ = ∑ x : Word, a x := marginal_total a T

/-- The six-site marginal at deficit 32 has a full binary box of nonintegral
outcomes, and its five-site line totals are zero or one. -/
theorem deficit_eq_thirtyTwo_binary (a : Word → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hsmall : ∀ T : Sites, T.card ≤ 5 → ∀ x, ∃ m : ℤ, (m : ℝ) = marginal a T x)
    (hfraction : ∃ x, ¬ ∃ m : ℤ, (m : ℝ) = a x) (htotal : ∑ x : Word, a x = 32) :
    ∃ S : Sites, S.card = 6 ∧ ∃ allowed : Fin 11 → Finset (Fin 3),
      (∀ i ∈ S, (allowed i).card = 2) ∧
      (∀ x, 0 < a x → ∀ i ∈ S, x i ∈ allowed i) ∧
      (∀ z, mask S z = z → (∀ i ∈ S, z i ∈ allowed i) →
        ¬ ∃ m : ℤ, (m : ℝ) = marginal a S z) ∧
      (∀ j ∈ S, ∀ u, marginal a (S.erase j) u = 0 ∨ marginal a (S.erase j) u = 1) := by
  classical
  obtain ⟨x, hx⟩ := hfraction
  have hex : ∃ n : ℕ, ∃ S : Sites, S.card = n ∧
      ∃ x, ¬ Integral (marginal a S x) :=
    ⟨univ.card, univ, rfl, x, by simpa [marginal_univ, Integral] using hx⟩
  obtain ⟨S, hc, y, hy⟩ := Nat.find_spec hex
  have h6 : 6 ≤ S.card := by
    by_contra h
    exact hy (hsmall S (by omega) y)
  have hmin : ∀ T : Sites, T.card < S.card → ∀ z, Integral (marginal a T z) := by
    intro T hT z
    by_contra hn
    exact (Nat.find_min hex (hc ▸ hT)) ⟨T, rfl, z, hn⟩
  let H := fractionalOutcomes a S
  have hne : H.Nonempty := ⟨y, mem_fractional.mpr hy⟩
  have hcard : S.card = 6 := by
    have hb := deficit_lower a ha (card_pos.mp (by omega : 0 < S.card)) hmin hne
    rw [htotal] at hb
    by_contra h
    have hp : (64 : ℝ) ≤ 2 ^ (S.card - 1) := by
      have hm : (2 : ℝ) ^ 6 ≤ 2 ^ (S.card - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at hm
      exact hm
    linarith
  let allowed (i : Fin 11) := H.image fun x => x i
  have hcounts (j : Fin 11) (hj : j ∈ S) :
      (H.image (mask (S.erase j))).card = 32 := by
    have hT : (S.erase j).card = 5 := by rw [card_erase_of_mem hj, hcard]
    have hlo := projection_card_lower a hmin hne (S.erase j) (erase_subset j S)
    have hhi := projection_mass_upper a ha (erase_subset j S) (hsmall _ (by omega))
    rw [htotal] at hhi
    have hhi' : (H.image (mask (S.erase j))).card ≤ 32 := by exact_mod_cast hhi
    change 2 ^ (S.erase j).card ≤ (H.image (mask (S.erase j))).card at hlo
    rw [hT] at hlo
    omega
  have hallowed (i : Fin 11) (hi : i ∈ S) : (allowed i).card = 2 := by
    obtain ⟨j, hj, hji⟩ := exists_other_site hcard i
    let T := S.erase j
    have hiT : i ∈ T := mem_erase.mpr ⟨hji.symm, hi⟩
    have hT : T.card = 5 := by rw [show T = S.erase j from rfl, card_erase_of_mem hj, hcard]
    have hU := projection_extend a hmin {i} (T.erase i)
      (singleton_subset_iff.mpr hi) ((erase_subset i T).trans (erase_subset j S))
      (by simp)
    have hUnion : ({i} : Sites) ∪ T.erase i = T := by
      rw [singleton_union, insert_erase hiT]
    have hI : (T.erase i).card = 4 := by rw [card_erase_of_mem hiT, hT]
    rw [hUnion, hI, hcounts j hj] at hU
    change 2 ^ 4 * (H.image (mask {i})).card ≤ 32 at hU
    norm_num at hU
    have hle : (allowed i).card ≤ (H.image (mask {i})).card := by
      apply card_le_card_of_injOn (fun c => mask {i} (fun _ => c))
      · intro c hc
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hc
        refine mem_image.mpr ⟨z, hz, ?_⟩
        apply (mask_eq_iff _ _ _).2
        intro k hk
        rw [mem_singleton.mp hk]
      · intro c _ d _ he
        simpa [mask] using congrFun he i
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y₀, hy₀, hyx, hyrest⟩ := fractional_neighbor a hmin hx₀ hi
    have hdiff := erased_neighbors_differ
      (marginal_canonical (mem_fractional.mp hx₀)) (marginal_canonical (mem_fractional.mp hy₀))
      hyx hyrest
    have htwo : 1 < (allowed i).card :=
      one_lt_card.mpr ⟨y₀ i, mem_image_of_mem _ hy₀, x₀ i, mem_image_of_mem _ hx₀, hdiff⟩
    omega
  refine ⟨S, hcard, allowed, hallowed, ?_, ?_, ?_⟩
  · intro z hz i hi
    obtain ⟨j, hj, hji⟩ := exists_other_site hcard i
    let T := S.erase j
    let U := H.image (mask T)
    have hiT : i ∈ T := mem_erase.mpr ⟨hji.symm, hi⟩
    have hT : T.card = 5 := by rw [show T = S.erase j from rfl, card_erase_of_mem hj, hcard]
    have hTU : U.card = 32 := hcounts j hj
    have hpos : 0 < marginal a T (mask T z) := by
      unfold marginal
      exact sum_pos' (fun t _ => by split_ifs <;> simp [ha]) ⟨z, mem_univ _, by simpa⟩
    have hmem : mask T z ∈ U := by
      by_contra hnot
      have hlo : (32 : ℝ) ≤ ∑ u ∈ U, marginal a T u := by
        rw [← show ((U.card : ℕ) : ℝ) = 32 by exact_mod_cast hTU]
        simpa using sum_le_sum fun u hu =>
          projection_integral_unit a ha (erase_subset j S) (hsmall T (le_of_eq hT)) hu
      have hsum : ∑ u ∈ insert (mask T z) U, marginal a T u ≤ 32 := by
        rw [← htotal, ← marginal_total a T]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => marginal_nonneg ha T u
      rw [sum_insert hnot] at hsum
      linarith
    obtain ⟨w, hw, hwz⟩ := mem_image.mp hmem
    exact mem_image.mpr ⟨w, hw, (mask_eq_iff _ _ _).1 hwz i hiT⟩

  · intro z hz hzallow
    have match_sites (T : Sites) (hTS : T ⊆ S) :
        ∃ w ∈ H, ∀ i ∈ T, w i = z i := by
      induction T using Finset.induction_on with
      | empty =>
        obtain ⟨w, hw⟩ := hne
        exact ⟨w, hw, by simp⟩
      | insert i T hiT ih =>
        have hi := hTS (mem_insert_self i T)
        obtain ⟨w, hw, hagree⟩ := ih ((subset_insert i T).trans hTS)
        by_cases hwi : w i = z i
        · exact ⟨w, hw, fun j hj => by
            rcases mem_insert.mp hj with rfl | hj
            · exact hwi
            · exact hagree j hj⟩
        · obtain ⟨v, hv, hvw, hrest⟩ := fractional_neighbor a hmin hw hi
          have hdiff := erased_neighbors_differ (marginal_canonical (mem_fractional.mp hw))
            (marginal_canonical (mem_fractional.mp hv)) hvw hrest
          have heq : v i = z i := by
            by_contra hn
            have hne₂ : 1 < ((allowed i).erase (w i)).card :=
              one_lt_card.mpr ⟨v i, mem_erase.mpr ⟨hdiff, mem_image_of_mem _ hv⟩,
                z i, mem_erase.mpr ⟨fun he => hwi he.symm, hzallow i hi⟩, hn⟩
            rw [card_erase_of_mem (mem_image_of_mem _ hw), hallowed i hi] at hne₂
            omega
          refine ⟨v, hv, ?_⟩
          intro j hj
          rcases mem_insert.mp hj with rfl | hj
          · exact heq
          · exact ((mask_eq_iff _ _ _).mp hrest j
              (mem_erase.mpr ⟨fun hej => hiT (hej ▸ hj), hTS (mem_insert_of_mem hj)⟩)).trans
                (hagree j hj)
    obtain ⟨w, hw, heq⟩ := match_sites S Subset.rfl
    have hwz : w = z := by
      rw [← marginal_canonical (mem_fractional.mp hw), ← hz]
      exact (mask_eq_iff _ _ _).mpr heq
    subst w
    exact mem_fractional.mp hw
  · intro j hj u
    let T := S.erase j
    let U := H.image (mask T)
    have hT : T.card = 5 := by rw [show T = S.erase j from rfl, card_erase_of_mem hj, hcard]
    have hUc : U.card = 32 := hcounts j hj
    have hle (v : Word) (hv : v ∈ U) : 1 ≤ marginal a T v :=
      projection_integral_unit a ha (erase_subset j S) (hsmall T (le_of_eq hT)) hv
    have h32 : (32 : ℝ) ≤ ∑ u ∈ U, marginal a T u := by
      have hh : (∑ _ ∈ U, (1 : ℝ)) ≤ ∑ u ∈ U, marginal a T u := sum_le_sum hle
      simpa [hUc] using hh
    have htot : ∑ v : Word, marginal a T v = 32 := (marginal_total a T).trans htotal
    have hsum : ∑ v ∈ U, marginal a T v = 32 :=
      le_antisymm (htot ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun v _ _ => marginal_nonneg ha T v)) h32
    by_cases hu : u ∈ U
    · right
      have hz : ∑ v ∈ U, (marginal a T v - 1) = 0 := by
        rw [sum_sub_distrib, hsum]
        simp [hUc]
      have hh := (sum_eq_zero_iff_of_nonneg fun v hv => sub_nonneg.mpr (hle v hv)).mp hz u hu
      linarith
    · left
      have hh : ∑ v ∈ insert u U, marginal a T v ≤ 32 :=
        htot ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => marginal_nonneg ha T v)
      rw [sum_insert hu, hsum] at hh
      linarith [marginal_nonneg ha T u]

/-- At deficit 32, fractional weights use two allowed symbols on each of six sites. -/
theorem deficit_eq_thirtyTwo_box (a : Word → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hsmall : ∀ T : Sites, T.card ≤ 5 → ∀ x, ∃ m : ℤ, (m : ℝ) = marginal a T x)
    (hfraction : ∃ x, ¬ ∃ m : ℤ, (m : ℝ) = a x) (htotal : ∑ x : Word, a x = 32) :
    ∃ S : Sites, S.card = 6 ∧ ∃ allowed : Fin 11 → Finset (Fin 3),
      (∀ i ∈ S, (allowed i).card = 2) ∧
      (∀ x, 0 < a x → ∀ i ∈ S, x i ∈ allowed i) := by
  obtain ⟨S, hS, allowed, hc, hbox, _, _⟩ :=
    deficit_eq_thirtyTwo_binary a ha hsmall hfraction htotal
  exact ⟨S, hS, allowed, hc, hbox⟩

/-- Equality at 761 terms forces the six-site fractional box and unit line totals. -/
theorem ame_11_3_support_eq_761_binary {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (hs : {x : Word | ψ x ≠ 0}.ncard = 761) :
    ∃ S : Sites, S.card = 6 ∧ ∃ allowed : Fin 11 → Finset (Fin 3),
      (∀ i ∈ S, (allowed i).card = 2) ∧
      (∀ x, 0 < ‖ψ x‖ ^ 2 → ‖ψ x‖ ^ 2 < 1 / 729 → ∀ i ∈ S, x i ∈ allowed i) ∧
      (∀ z, mask S z = z → (∀ i ∈ S, z i ∈ allowed i) →
        ¬ ∃ m : ℤ, (m : ℝ) = marginal (probabilityDeficit ψ) S z) ∧
      (∀ j ∈ S, ∀ u, marginal (probabilityDeficit ψ) (S.erase j) u = 0 ∨
        marginal (probabilityDeficit ψ) (S.erase j) u = 1) := by
  classical
  rw [AME113.ncard_eq_card_supp] at hs
  have ht := deficit_total hψ
  rw [hs] at ht
  norm_num at ht
  have he : ∃ x, 0 < probabilityDeficit ψ x := by
    by_contra hn
    push Not at hn
    have hz (x : Word) : probabilityDeficit ψ x = 0 :=
      le_antisymm (hn x) (deficit_range hψ x).1
    simp_rw [hz, sum_const_zero] at ht
    norm_num at ht
  obtain ⟨x, hx⟩ := he
  obtain ⟨S, hc, allowed, hcount, hbox, hfull, hlines⟩ :=
    deficit_eq_thirtyTwo_binary (probabilityDeficit ψ) (fun y => (deficit_range hψ y).1)
      (deficit_marginal_integral hψ) ⟨x, not_integral_of_between hx (deficit_range hψ x).2⟩ ht
  refine ⟨S, hc, allowed, hcount, ?_, hfull, hlines⟩
  intro y hy0 hy1
  have hne : ψ y ≠ 0 := by
    intro hzero
    simp [hzero] at hy0
  apply hbox y
  simp [probabilityDeficit, hne]
  linarith

/-- Equality at 761 terms confines every intermediate probability to two
allowed symbols at each of six sites. -/
theorem ame_11_3_support_eq_761_box {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (hs : {x : Word | ψ x ≠ 0}.ncard = 761) :
    ∃ S : Sites, S.card = 6 ∧ ∃ allowed : Fin 11 → Finset (Fin 3),
      (∀ i ∈ S, (allowed i).card = 2) ∧
      (∀ x, 0 < ‖ψ x‖ ^ 2 → ‖ψ x‖ ^ 2 < 1 / 729 → ∀ i ∈ S, x i ∈ allowed i) := by
  obtain ⟨S, hS, allowed, hc, hb, _, _⟩ := ame_11_3_support_eq_761_binary hψ hs
  exact ⟨S, hS, allowed, hc, hb⟩

/-- Label vertices of the selected binary box by the set of changed sites. -/
def binaryVertex (S : Sites) (lo hi : Word) (T : Sites) : Word :=
  mask S fun i => if i ∈ T then hi i else lo i

private theorem binary_marginal_parity (a : Word → ℝ) (ha : ∀ x, 0 ≤ a x)
    (S : Sites) (hS : S.Nonempty) (lo hi : Word) (hd : ∀ i ∈ S, lo i ≠ hi i)
    (hb : ∀ x, 0 < a x → ∀ i ∈ S, x i = lo i ∨ x i = hi i)
    (hf : ∀ T : Sites, T ⊆ S → ¬ Integral (marginal a S (binaryVertex S lo hi T)))
    (hl : ∀ j ∈ S, ∀ u, marginal a (S.erase j) u = 0 ∨ marginal a (S.erase j) u = 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ T : Sites, T ⊆ S →
      marginal a S (binaryVertex S lo hi T) = if T.card % 2 = 0 then t else 1-t := by
  classical
  let F (T : Sites) := marginal a S (binaryVertex S lo hi T)
  have hpos (T : Sites) (hT : T ⊆ S) : 0 < F T :=
    marginal_positive_of_nonintegral ha (hf T hT)
  have hzero (z : Word) (hz : 0 < marginal a S z) :
      mask S z = z ∧ ∀ i ∈ S, z i = lo i ∨ z i = hi i := by
    by_contra h
    have he : marginal a S z = 0 := by
      unfold marginal
      apply sum_eq_zero
      intro x _
      split_ifs with hmask
      · by_contra hx
        have hxp : 0 < a x := lt_of_le_of_ne (ha x) (Ne.symm hx)
        apply h
        refine ⟨hmask ▸ mask_comp (Subset.rfl : S ⊆ S) x, ?_⟩
        intro i hci
        rw [← hmask]
        simpa [mask, hci] using hb x hxp i hci
      · rfl
    linarith
  have hedge (T : Sites) (hT : T ⊆ S) (j : Fin 11) (hjS : j ∈ S) (hj : j ∉ T) :
      F T + F (insert j T) = 1 := by
    let w := binaryVertex S lo hi T
    let v := binaryVertex S lo hi (insert j T)
    let U := S.erase j
    have huv : mask U v = mask U w := by
      apply (mask_eq_iff U _ _).mpr
      intro i hiU
      have hiS := (erase_subset j S) hiU
      have hij := (mem_erase.mp hiU).1
      simp [v, w, binaryVertex, mask, hiS, hij]
    have hwj : w j = lo j := by simp [w, binaryVertex, mask, hjS, hj]
    have hvj : v j = hi j := by simp [v, binaryVertex, mask, hjS]
    have hne : w ≠ v := by
      intro h
      exact hd j hjS (hwj.symm.trans ((congrFun h j).trans hvj))
    have hz (z : Word) (hzu : mask U z = mask U w) (hp : 0 < marginal a S z) :
        z = w ∨ z = v := by
      have ⟨hcan, hbox⟩ := hzero z hp
      have hm (i : Fin 11) (hi : i ∈ U) : z i = w i :=
        (mask_eq_iff U z w).mp hzu i hi
      obtain hjz | hjz := hbox j hjS
      · left
        rw [← hcan]
        change mask S z = mask S _
        apply (mask_eq_iff S _ _).mpr
        intro i hiS
        by_cases eq : i = j
        · subst i
          rw [if_neg hj, hjz]
        · have hw := hm i (mem_erase.mpr ⟨eq, hiS⟩)
          simpa [w, binaryVertex, mask, hiS] using hw
      · right
        rw [← hcan]
        change mask S z = mask S _
        apply (mask_eq_iff S _ _).mpr
        intro i hiS
        by_cases eq : i = j
        · subst i
          simp [hjz]
        · have hw := hm i (mem_erase.mpr ⟨eq, hiS⟩)
          simpa [w, binaryVertex, mask, hiS, eq] using hw
    let fiber := (univ : Finset Word).filter fun z => mask U z = mask U w
    have hsub : ({w, v} : Finset Word) ⊆ fiber := by
      intro z h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · simp [fiber]
      · simp [fiber, huv]
    have hline : F T + F (insert j T) = marginal a U (mask U w) := by
      rw [← marginal_comp a (erase_subset j S)]
      change _ = ∑ z ∈ fiber, marginal a S z
      rw [← sum_subset hsub]
      · rw [sum_pair hne]
      · intro z hzf hzp
        apply le_antisymm _ (marginal_nonneg ha S z)
        by_contra! hp
        exact hzp (by simp only [mem_insert, mem_singleton]; exact hz z (mem_filter.mp hzf).2 hp)
    rcases hl j hjS (mask U w) with h | h
    · rw [h] at hline
      have hp := hpos T hT
      have hq := hpos (insert j T) (insert_subset hjS hT)
      linarith
    · exact hline.trans h
  let t := F ∅
  have ht : 0 < t := hpos ∅ (empty_subset S)
  obtain ⟨j, hj⟩ := hS
  have hlt : t < 1 := by
    have he := hedge ∅ (empty_subset S) j hj (notMem_empty j)
    have hp := hpos (insert j ∅) (insert_subset hj (empty_subset S))
    linarith
  refine ⟨t, ht, hlt, ?_⟩
  intro T hT
  change F T = _
  induction T using Finset.induction_on with
  | empty => simp [t]
  | @insert j T hj ih =>
    have hjS := hT (mem_insert_self j T)
    have hTS := (subset_insert j T).trans hT
    have he := hedge T hTS j hjS hj
    have hp := ih hTS
    rw [card_insert_of_notMem hj]
    by_cases h : T.card % 2 = 0
    · have h' : (T.card + 1) % 2 ≠ 0 := by omega
      simp only [if_neg h']
      rw [if_pos h] at hp
      linarith
    · have h' : (T.card + 1) % 2 = 0 := by omega
      simp only [if_pos h']
      rw [if_neg h] at hp
      linarith

/-- Equality at 761 amplitudes forces the six-site deficit marginal to
alternate between two complementary values on the binary box. -/
theorem ame_11_3_support_eq_761_parity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (hs : {x : Word | ψ x ≠ 0}.ncard = 761) :
    ∃ S : Sites, S.card = 6 ∧ ∃ lo hi : Word,
      (∀ i ∈ S, lo i ≠ hi i) ∧
      (∀ x, 0 < ‖ψ x‖^2 → ‖ψ x‖^2 < 1/729 → ∀ i ∈ S, x i = lo i ∨ x i = hi i) ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ T : Sites, T ⊆ S →
        marginal (probabilityDeficit ψ) S (binaryVertex S lo hi T) =
          if T.card % 2 = 0 then t else 1-t := by
  classical
  obtain ⟨S, hS, allowed, hc, hb, hf, hl⟩ := ame_11_3_support_eq_761_binary hψ hs
  have hh (i : Fin 11) : ∃ a b : Fin 3, i ∈ S → a ≠ b ∧ allowed i = {a,b} := by
    by_cases hi : i ∈ S
    · obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (hc i hi)
      exact ⟨a, b, fun _ => ⟨hab, he⟩⟩
    · exact ⟨0, 1, fun h => (hi h).elim⟩
  choose lo hi hh using hh
  have hab (i : Fin 11) (hiS : i ∈ S) : lo i ≠ hi i := (hh i hiS).1
  have hmembers (i : Fin 11) (hiS : i ∈ S) (c : Fin 3) :
      c ∈ allowed i ↔ c = lo i ∨ c = hi i := by simp [(hh i hiS).2]
  refine ⟨S, hS, lo, hi, hab, fun x hx hx' i hiS => (hmembers i hiS _).mp (hb x hx hx' i hiS), ?_⟩
  apply binary_marginal_parity _ (fun y => (deficit_range hψ y).1) S
    (card_pos.mp (by omega)) lo hi hab _ _ hl
  · intro x hx i hiS
    by_cases hn : ψ x = 0
    · simp [probabilityDeficit, hn] at hx
    · have hp : 0 < ‖ψ x‖^2 := sq_pos_of_ne_zero (by simpa using hn)
      have hlt : ‖ψ x‖^2 < 1/729 := by
        simp only [probabilityDeficit, if_pos hn] at hx
        linarith
      exact (hmembers i hiS _).mp (hb x hp hlt i hiS)
  · intro T _
    apply hf
    · exact mask_comp (Subset.rfl : S ⊆ S) _
    · intro i hiS
      apply (hmembers i hiS _).mpr
      by_cases hT : i ∈ T <;> simp [binaryVertex, mask, hiS, hT]

end AME113Results
