import Mathlib

/-!
# Fractional support gap for uniform finite marginals

Proof draft: weights are scaled so each positive entry is at most 1,
and each t-coordinate fibre has total mass m. Lower-order fibre masses
are integral (as they are for a scaled t-wise uniform distribution).

No new axioms or admitted proofs. Compilation must be checked.
-/

open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace AME

section Integrality

def IntegralMass (r : ℝ) : Prop := ∃ z : ℤ, r = (z : ℝ)

private theorem integral_sum {X : Type*} (A : Finset X) (f : X → ℝ)
    (h : ∀ x ∈ A, IntegralMass (f x)) :
    IntegralMass (∑ x ∈ A, f x) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x A hx ih =>
    obtain ⟨a, ha⟩ := h x (Finset.mem_insert_self _ _)
    obtain ⟨b, hb⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    refine ⟨a + b, ?_⟩
    rw [Finset.sum_insert hx, ha, hb]
    push_cast <;> ring

private theorem integral_sub {a b : ℝ}
    (ha : IntegralMass a) (hb : IntegralMass b) : IntegralMass (a - b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨x - y, by rw [hx, hy]; push_cast <;> ring⟩

private theorem integral_one_of_pos {a : ℝ}
    (h : IntegralMass a) (hp : 0 < a) (hb : a ≤ 1) : a = 1 := by
  obtain ⟨z, rfl⟩ := h
  have hz : (0 : ℤ) < z := by exact_mod_cast hp
  have hz' : z ≤ 1 := by exact_mod_cast hb
  have : z = 1 := by omega
  simp [this]

end Integrality

section FiniteCoordinates

variable {ι α : Type*} [Fintype ι] [Fintype α]
  [DecidableEq ι] [DecidableEq α] [Inhabited α]

/-- Masking is a concrete representation of restriction to a coordinate set. -/
def mask (S : Finset ι) (x : ι → α) : ι → α :=
  fun i => if i ∈ S then x i else default

private theorem mask_comp {T S : Finset ι} (h : T ⊆ S) (x : ι → α) :
    mask T (mask S x) = mask T x := by
  funext i
  by_cases hi : i ∈ T
  · simp [mask, hi, h hi]
  · simp [mask, hi]

private theorem mask_univ (x : ι → α) : mask Finset.univ x = x := by
  funext i
  simp [mask]

def keys (S : Finset ι) : Finset (ι → α) :=
  Finset.univ.image (mask S)

private theorem mem_keys (S : Finset ι) (x : ι → α) :
    mask S x ∈ keys S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

private theorem key_fixed {S : Finset ι} {x : ι → α} (h : x ∈ keys S) :
    mask S x = x := by
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
  exact mask_comp (show S ⊆ S from fun _ h => h) y

private theorem keys_card (S : Finset ι) :
    (keys (α := α) S).card = Fintype.card α ^ S.card := by
  let extend : (↥S → α) → (ι → α) :=
    fun f i => if h : i ∈ S then f ⟨i, h⟩ else default
  have hinj : Function.Injective extend := by
    intro f g h
    funext i
    have hh := congrFun h i.val
    simpa [extend, i.property] using hh
  have heq : keys (α := α) S = Finset.univ.image extend := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨fun i => y i.val, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S <;> simp [extend, mask, hi]
    · intro hx
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨extend f, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i ∈ S <;> simp [extend, mask, hi]
  rw [heq, Finset.card_image_of_injective _ hinj]
  simp [Fintype.card_fun]

def fibre (S : Finset ι) (y : ι → α) : Finset (ι → α) :=
  Finset.univ.filter (fun x => mask S x = y)

def mass (w : (ι → α) → ℝ) (S : Finset ι) (y : ι → α) : ℝ :=
  ∑ x ∈ fibre S y, w x

private theorem mass_univ (w : (ι → α) → ℝ) (x : ι → α) :
    mass w Finset.univ x = w x := by
  have heq : fibre Finset.univ x = {x} := by
    ext z
    simp [fibre, mask_univ]
  simp [mass, heq]

private theorem mass_refine (w : (ι → α) → ℝ) {T S : Finset ι}
    (hTS : T ⊆ S) (y : ι → α) :
    mass w T y =
      ∑ z ∈ (keys S).filter (fun z => mask T z = y), mass w S z := by
  classical
  let B := (keys S).filter (fun z => mask T z = y)
  have hmap : ∀ x ∈ fibre T y, mask S x ∈ B := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨mem_keys S x, ?_⟩
    rw [mask_comp hTS]
    exact (Finset.mem_filter.mp hx).2
  symm
  change (∑ z ∈ B, mass w S z) = ∑ x ∈ fibre T y, w x
  calc
    (∑ z ∈ B, mass w S z) =
        ∑ z ∈ B, ∑ x ∈ (fibre T y).filter (fun x => mask S x = z), w x := by
      apply Finset.sum_congr rfl
      intro z hz
      have hzT : mask T z = y := (Finset.mem_filter.mp hz).2
      have heq : (fibre T y).filter (fun x => mask S x = z) = fibre S z := by
        ext x
        simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro hx
          refine ⟨?_, hx⟩
          rw [← mask_comp hTS x, hx, hzT]
      rw [heq]
      rfl
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap w

/-- Count a finite set by its fibres. -/
private theorem count_fibres {X Y : Type*} [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (f : X → Y)
    (h : ∀ x ∈ A, f x ∈ B) :
    A.card = ∑ y ∈ B, (A.filter (fun x => f x = y)).card := by
  simpa using (Finset.sum_fiberwise_of_maps_to h (fun _ => (1 : ℕ))).symm

/-- If every point of H has a partner differing only at each requested
coordinate, projection onto those coordinates has at least 2^|T| values. -/
private theorem projection_doubles (H : Finset (ι → α)) (S : Finset ι)
    (hne : H.Nonempty)
    (hpartner : ∀ x ∈ H, ∀ i ∈ S, ∃ z ∈ H,
      z i ≠ x i ∧ ∀ j, j ≠ i → z j = x j) :
    ∀ T : Finset ι, T ⊆ S → 2 ^ T.card ≤ (H.image (mask T)).card := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simpa using (Finset.card_pos.mpr (hne.image (mask (∅ : Finset ι))))
  | @insert i T hi ih =>
    intro hTS
    have hT : T ⊆ S := fun j hj => hTS (Finset.mem_insert_of_mem hj)
    have hiS : i ∈ S := hTS (Finset.mem_insert_self _ _)
    let A := H.image (mask (insert i T))
    let B := H.image (mask T)
    have hsub : T ⊆ insert i T := fun j hj => Finset.mem_insert_of_mem hj
    have hmap : ∀ x ∈ A, mask T x ∈ B := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [mask_comp hsub]
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have htwo : ∀ y ∈ B, 2 ≤ (A.filter (fun x => mask T x = y)).card := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, hz, hdiff, hagree⟩ := hpartner x hx i hiS
      have hmask : mask T z = mask T x := by
        funext j
        by_cases hj : j ∈ T
        · have hji : j ≠ i := by
            intro e
            subst j
            exact hi hj
          simp [mask, hj, hagree j hji]
        · simp [mask, hj]
      have hxa : mask (insert i T) x ∈ A.filter (fun x' => mask T x' = mask T x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, mask_comp hsub x⟩
      have hza : mask (insert i T) z ∈ A.filter (fun x' => mask T x' = mask T x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩,
          (mask_comp hsub z).trans hmask⟩
      have hneq : mask (insert i T) z ≠ mask (insert i T) x := by
        intro e
        apply hdiff
        simpa [mask] using congrFun e i
      have hlt : 1 < (A.filter (fun x' => mask T x' = mask T x)).card :=
        Finset.one_lt_card.mpr ⟨_, hza, _, hxa, hneq⟩
      omega
    have hcount := count_fibres A B (mask T) hmap
    have hbound : 2 * B.card ≤ A.card := by
      rw [hcount]
      calc
        2 * B.card = ∑ y ∈ B, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum htwo
    change 2 ^ (insert i T).card ≤ A.card
    rw [Finset.card_insert_of_not_mem hi, pow_succ]
    have hprev : 2 ^ T.card ≤ B.card := ih hT
    omega

/-- Named filter keeps the classical decidability instance internal. -/
def fractionalKeys (w : (ι → α) → ℝ) (T : Finset ι) : Finset (ι → α) :=
  (keys T).filter (fun y => ∃ x ∈ fibre T y, ¬ IntegralMass (w x))

private theorem mem_fractionalKeys (w : (ι → α) → ℝ) (T : Finset ι) (y : ι → α) :
    y ∈ fractionalKeys w T ↔ y ∈ keys T ∧ ∃ x ∈ fibre T y, ¬ IntegralMass (w x) := by
  simp only [fractionalKeys, Finset.mem_filter]

/-- Minimal nonintegral marginals have no singleton coordinate fibres. -/
private theorem fractional_projection (w : (ι → α) → ℝ) (t : ℕ)
    (hsmall : ∀ S : Finset ι, S.card ≤ t → ∀ y, IntegralMass (mass w S y))
    (hf : ∃ x, ¬ IntegralMass (w x)) :
    ∃ T : Finset ι, T.card = t ∧
      2 ^ t ≤ (fractionalKeys w T).card := by
  classical
  let P (k : ℕ) := ∃ S : Finset ι, S.card = k ∧
    ∃ y ∈ keys S, ¬ IntegralMass (mass w S y)
  have hex : ∃ k, P k := by
    obtain ⟨x, hx⟩ := hf
    refine ⟨Finset.univ.card, Finset.univ, rfl, mask Finset.univ x, mem_keys _ _, ?_⟩
    rwa [mask_univ, mass_univ]
  obtain ⟨S, hSc, y, hy, hyf⟩ := Nat.find_spec hex
  have hmin : ∀ R : Finset ι, R.card < S.card → ∀ z ∈ keys R,
      IntegralMass (mass w R z) := by
    intro R hR z hz
    by_contra hn
    have hle := Nat.find_min' hex (show P R.card from ⟨R, rfl, z, hz, hn⟩)
    omega
  have htS : t < S.card := by
    by_contra h
    exact hyf (hsmall S (by omega) y)
  let H := (keys S).filter (fun z => ¬ IntegralMass (mass w S z))
  have hne : H.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hy, hyf⟩⟩
  have hpartner : ∀ x ∈ H, ∀ i ∈ S, ∃ z ∈ H,
      z i ≠ x i ∧ ∀ j, j ≠ i → z j = x j := by
    intro x hx i hi
    have hxK := (Finset.mem_filter.mp hx).1
    have hxF := (Finset.mem_filter.mp hx).2
    let R := S.erase i
    let B := (keys S).filter (fun z => mask R z = mask R x)
    have hRS : R ⊆ S := Finset.erase_subset _ _
    have hRc : R.card < S.card := Finset.card_erase_lt_of_mem hi
    have hxB : x ∈ B := Finset.mem_filter.mpr ⟨hxK, rfl⟩
    have htotal := hmin R hRc (mask R x) (mem_keys R x)
    rw [mass_refine w hRS] at htotal
    change IntegralMass (∑ z ∈ B, mass w S z) at htotal
    have hexz : ∃ z ∈ B.erase x, ¬ IntegralMass (mass w S z) := by
      by_contra hn
      push_neg at hn
      have hrest := integral_sum (B.erase x) (mass w S) hn
      have hsplit : (∑ z ∈ B.erase x, mass w S z) + mass w S x =
          ∑ z ∈ B, mass w S z := Finset.sum_erase_add _ _ hxB
      have heq : mass w S x =
          (∑ z ∈ B, mass w S z) - ∑ z ∈ B.erase x, mass w S z := by linarith
      apply hxF
      rw [heq]
      exact integral_sub htotal hrest
    obtain ⟨z, hz, hzF⟩ := hexz
    have hzB := (Finset.mem_erase.mp hz).2
    have hzx := (Finset.mem_erase.mp hz).1
    have hzK := (Finset.mem_filter.mp hzB).1
    have hzR := (Finset.mem_filter.mp hzB).2
    have hagree : ∀ j, j ≠ i → z j = x j := by
      intro j hj
      by_cases hjS : j ∈ S
      · have hjR : j ∈ R := Finset.mem_erase.mpr ⟨hj, hjS⟩
        simpa [mask, hjR] using congrFun hzR j
      · have h1 := congrFun (key_fixed hzK) j
        have h2 := congrFun (key_fixed hxK) j
        simp [mask, hjS] at h1 h2
        exact h1.symm.trans h2
    refine ⟨z, Finset.mem_filter.mpr ⟨hzK, hzF⟩, ?_, hagree⟩
    intro hzi
    apply hzx
    funext j
    by_cases hj : j = i
    · simpa [hj] using hzi
    · exact hagree j hj
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (show t ≤ S.card by omega)
  refine ⟨T, hTc, ?_⟩
  have hcard := projection_doubles H S hne hpartner T hTS
  rw [hTc] at hcard
  apply hcard.trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hxF := (Finset.mem_filter.mp hx).2
  have hfx : ∃ a ∈ fibre S x, ¬ IntegralMass (w a) := by
    by_contra hn
    push_neg at hn
    exact hxF (integral_sum (fibre S x) w hn)
  obtain ⟨a, ha, haF⟩ := hfx
  refine (mem_fractionalKeys w T (mask T x)).mpr ⟨mem_keys T x, a, ?_, haF⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [← mask_comp hTS a, (Finset.mem_filter.mp ha).2]

def support (w : (ι → α) → ℝ) : Finset (ι → α) :=
  Finset.univ.filter (fun x => 0 < w x)

private theorem support_mass (w : (ι → α) → ℝ) (hn : ∀ x, 0 ≤ w x)
    (T : Finset ι) (y : ι → α) :
    mass w T y = ∑ x ∈ (support w).filter (fun x => mask T x = y), w x := by
  classical
  symm
  apply Finset.sum_subset
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro x hx hnot
    have hnp : ¬ 0 < w x := by
      intro hp
      exact hnot (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, (Finset.mem_filter.mp hx).2⟩)
    exact le_antisymm (le_of_not_gt hnp) (hn x)

/-- Full support dichotomy for scaled real weights. No rationality assumption. -/
theorem fractional_support_gap (w : (ι → α) → ℝ) (m t : ℕ)
    (ht : t ≤ Fintype.card ι)
    (hn : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ 1)
    (hsmall : ∀ S : Finset ι, S.card ≤ t → ∀ y, IntegralMass (mass w S y))
    (hunif : ∀ S : Finset ι, S.card = t → ∀ y ∈ keys S, mass w S y = (m : ℝ)) :
    (support w).card = m * Fintype.card α ^ t ∨
    m * Fintype.card α ^ t + 2 ^ t ≤ (support w).card := by
  classical
  have hcount (T : Finset ι) :
      (support w).card = ∑ y ∈ keys T, ((support w).filter (fun x => mask T x = y)).card :=
    count_fibres _ _ _ (fun x _ => mem_keys T x)
  by_cases hf : ∃ x, ¬ IntegralMass (w x)
  · right
    obtain ⟨T, hTc, hfrac⟩ := fractional_projection w t hsmall hf
    let F := fractionalKeys w T
    have hge : ∀ y ∈ keys T,
        m + (if y ∈ F then 1 else 0) ≤ ((support w).filter (fun x => mask T x = y)).card := by
      intro y hy
      let C := (support w).filter (fun x => mask T x = y)
      have hm : (∑ x ∈ C, w x) = (m : ℝ) :=
        (support_mass w hn T y).symm.trans (hunif T hTc y hy)
      by_cases hyF : y ∈ F
      · obtain ⟨x, hx, hxf⟩ := ((mem_fractionalKeys w T y).mp hyF).2
        have hpos : 0 < w x := by
          apply lt_of_le_of_ne (hn x)
          intro he
          exact hxf ⟨0, by simpa using he.symm⟩
        have hlt : w x < 1 := by
          apply lt_of_le_of_ne (hb x)
          intro he
          exact hxf ⟨1, by simpa using he⟩
        have hxC : x ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩, (Finset.mem_filter.mp hx).2⟩
        have hs : (∑ x ∈ C, w x) < ∑ _x ∈ C, (1 : ℝ) :=
          Finset.sum_lt_sum (fun x _ => hb x) ⟨x, hxC, hlt⟩
        rw [hm] at hs
        have hmc : m < C.card := by exact_mod_cast (show (m : ℝ) < (C.card : ℝ) by simpa using hs)
        change m + (if y ∈ F then 1 else 0) ≤ C.card
        rw [if_pos hyF]
        exact Nat.succ_le_of_lt hmc
      · have hs : (∑ x ∈ C, w x) ≤ ∑ _x ∈ C, (1 : ℝ) :=
          Finset.sum_le_sum (fun x _ => hb x)
        rw [hm] at hs
        have hmc : m ≤ C.card := by exact_mod_cast (show (m : ℝ) ≤ (C.card : ℝ) by simpa using hs)
        simpa [hyF] using hmc
    have hsum := Finset.sum_le_sum hge
    rw [Finset.sum_add_distrib] at hsum
    have hind : (∑ y ∈ keys T, if y ∈ F then (1 : ℕ) else 0) = F.card := by
      rw [← Finset.sum_filter]
      have heq : (keys T).filter (fun y => y ∈ F) = F := by
        ext y
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hy => ⟨((mem_fractionalKeys w T y).mp hy).1, hy⟩⟩
      rw [heq]
      simp
    rw [hind, ← hcount T] at hsum
    have hk : (keys (α := α) T).card = Fintype.card α ^ t := by rw [keys_card, hTc]
    have hbase : (∑ _y ∈ keys (α := α) T, m) = m * Fintype.card α ^ t := by
      simp [hk, Nat.mul_comm]
    rw [hbase] at hsum
    change 2 ^ t ≤ F.card at hfrac
    omega
  · left
    push_neg at hf
    obtain ⟨T, _, hTc⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (by simpa using ht)
    have hcard : ∀ y ∈ keys T,
        ((support w).filter (fun x => mask T x = y)).card = m := by
      intro y hy
      let C := (support w).filter (fun x => mask T x = y)
      have hm : (∑ x ∈ C, w x) = (m : ℝ) :=
        (support_mass w hn T y).symm.trans (hunif T hTc y hy)
      have hone : ∀ x ∈ C, w x = 1 := by
        intro x hx
        exact integral_one_of_pos (hf x)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 (hb x)
      rw [Finset.sum_congr rfl hone] at hm
      exact_mod_cast (show (C.card : ℝ) = (m : ℝ) by simpa using hm)
    rw [hcount T, Finset.sum_congr rfl hcard]
    simp [keys_card, hTc, Nat.mul_comm]

/-- The AME(11,3) numerical instance, conditional on the scaled marginal and
point-mass bounds. The separate exclusion of equality at 729 is not proved here. -/
theorem ternary_support_gap (w : (Fin 11 → Fin 3) → ℝ)
    (hn : ∀ x, 0 ≤ w x) (hb : ∀ x, w x ≤ 1)
    (hsmall : ∀ S : Finset (Fin 11), S.card ≤ 5 → ∀ y, IntegralMass (mass w S y))
    (hunif : ∀ S : Finset (Fin 11), S.card = 5 → ∀ y ∈ keys S, mass w S y = 3) :
    (support w).card = 729 ∨ 761 ≤ (support w).card := by
  simpa using fractional_support_gap w 3 5 (by decide) hn hb hsmall hunif

end FiniteCoordinates

#print axioms fractional_support_gap
#print axioms ternary_support_gap
end AME
