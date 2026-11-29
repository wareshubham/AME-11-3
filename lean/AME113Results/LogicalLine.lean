import AME113Results.LogicalLineCertificates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AME113Results.LogicalLine

open Finset
open scoped BigOperators

abbrev Table := Cell → ℝ

private def rowLinear (r : Row) : Module.Dual ℝ Table where
  toFun x := rowSum x r
  map_add' x y := by
    simp only [rowSum, ← sum_add_distrib]
    congr 1
    ext j
    split <;> simp
  map_smul' c x := by
    simp only [rowSum, RingHom.id_apply, smul_eq_mul, mul_sum]
    congr 1
    ext j
    split <;> simp_all

private def boundaryLinear (b : Boundary) : Module.Dual ℝ Table where
  toFun x := boundarySum x b
  map_add' x y := by
    simp only [boundarySum, ← sum_add_distrib]
    congr 1
    ext j
    split <;> simp
  map_smul' c x := by
    simp only [boundarySum, RingHom.id_apply, smul_eq_mul, mul_sum]
    congr 1
    ext j
    split <;> simp_all

private def upperForm (b : Boundary) : Module.Dual ℝ Table :=
  if b.val < 9 then -boundaryLinear b else boundaryLinear b

private def upperValue (b : Boundary) : ℝ := boundaryValue b

/-- The row normalization, coordinate nonnegativity and nine affine line bounds. -/
def Feasible (x : Table) : Prop :=
  (∀ r, rowSum x r = 4) ∧ (∀ b, upperForm b x ≤ upperValue b)

private theorem boundarySum_coordinate (x : Table) {b : Boundary} (hb : b.val < 9) :
    boundarySum x b = x ⟨b.val, hb⟩ := by
  classical
  rw [boundarySum, sum_eq_single ⟨b.val, hb⟩]
  · simp [onBoundary, hb]
  · intro j _ hj
    simp only [onBoundary, hb, if_true, beq_iff_eq]
    rw [if_neg]
    exact fun h => hj (Fin.ext h)
  · simp

private theorem feasible_nonneg {x : Table} (hx : Feasible x) (j : Cell) : 0 ≤ x j := by
  let b : Boundary := ⟨j.val, j.isLt.trans (by decide)⟩
  have hb : b.val < 9 := j.isLt
  have h := hx.2 b
  simp only [upperForm, hb, if_true, LinearMap.neg_apply, upperValue, boundaryValue,
    Int.cast_zero] at h
  change -(boundarySum x b) ≤ 0 at h
  rw [boundarySum_coordinate x hb] at h
  linarith

private theorem feasible_le {x : Table} (hx : Feasible x) (j : Cell) : x j ≤ 4 := by
  let r : Row := ⟨j.val / 3, by omega⟩
  have hin : inRow r j = true := by simp [inRow, r]
  have h := single_le_sum (f := fun k => if inRow r k then x k else 0)
    (fun k _ => by split <;> simp [feasible_nonneg hx k]) (mem_univ j)
  change (if inRow r j then x j else 0) ≤ rowSum x r at h
  simpa [hin, hx.1] using h

private theorem feasible_compact : IsCompact {x : Table | Feasible x} := by
  have hc : IsClosed {x : Table | Feasible x} := by
    change IsClosed ({x : Table | ∀ r, rowSum x r = 4} ∩
      {x : Table | ∀ b, upperForm b x ≤ upperValue b})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro r
      exact isClosed_eq (rowLinear r).continuous_of_finiteDimensional continuous_const
    · rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro b
      exact isClosed_le (upperForm b).continuous_of_finiteDimensional continuous_const
  exact (isCompact_Icc (a := (0 : Table)) (b := fun _ => (4 : ℝ))).of_isClosed_subset hc
    fun _ hx => ⟨feasible_nonneg hx, feasible_le hx⟩

private def objective (x : Table) : ℝ := ∑ j, x j ^ 2

private theorem objective_add_sub (x d : Table) :
    objective (x + d) + objective (x - d) = 2*objective x + 2*objective d := by
  simp only [objective, ← sum_add_distrib, mul_sum, Pi.add_apply, Pi.sub_apply]
  congr 1
  ext j
  ring

private theorem objective_pos {d : Table} (hd : d ≠ 0) : 0 < objective d := by
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  exact (sq_pos_of_ne_zero hj).trans_le (single_le_sum (f := fun k => d k ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j))

private theorem preserve_feasible {x d : Table} (hx : Feasible x)
    (hr : ∀ r, rowSum d r = 0)
    (ha : ∀ b, upperForm b x = upperValue b → upperForm b d = 0) :
    ∃ t : ℝ, 0 < t ∧ Feasible (x + t • d) ∧ Feasible (x - t • d) := by
  classical
  let gap := fun b => upperValue b - upperForm b x
  let step := fun b => if gap b = 0 then 1 else gap b / (1 + |upperForm b d|)
  have hgap (b : Boundary) : 0 ≤ gap b := sub_nonneg.mpr (hx.2 b)
  have hstep (b : Boundary) : 0 < step b := by
    dsimp [step]
    split
    · norm_num
    · exact div_pos (lt_of_le_of_ne (hgap b) (Ne.symm ‹_›)) (by positivity)
  let t := (univ : Finset Boundary).inf' univ_nonempty step
  have ht : 0 < t := (lt_inf'_iff _).mpr fun b _ => hstep b
  have htle (b : Boundary) : t ≤ step b := inf'_le _ (mem_univ b)
  have hbound (b : Boundary) : t * |upperForm b d| ≤ gap b := by
    by_cases h : gap b = 0
    · have hzero := ha b (sub_eq_zero.mp h).symm
      simp [h, hzero]
    · have hq := htle b
      simp only [step, if_neg h] at hq
      have hm := (le_div_iff₀ (show 0 < 1 + |upperForm b d| by positivity)).mp hq
      nlinarith
  refine ⟨t, ht, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro r
    change rowLinear r (x + t • d) = 4
    rw [map_add, map_smul]
    change rowSum x r + t * rowSum d r = 4
    simp [hx.1, hr]
  · intro b
    have h := mul_le_mul_of_nonneg_left (le_abs_self (upperForm b d)) ht.le
    simp only [map_add, map_smul, smul_eq_mul]
    dsimp [gap] at hbound
    linarith [hbound b]
  · intro r
    change rowLinear r (x - t • d) = 4
    rw [map_sub, map_smul]
    change rowSum x r - t * rowSum d r = 4
    simp [hx.1, hr]
  · intro b
    have h := mul_le_mul_of_nonneg_left (neg_abs_le (upperForm b d)) ht.le
    simp only [map_sub, map_smul, smul_eq_mul]
    dsimp [gap] at hbound
    linarith [hbound b]

private theorem max_perturbation_zero {x d : Table} (hx : Feasible x)
    (hm : IsMaxOn objective {x : Table | Feasible x} x)
    (hr : ∀ r, rowSum d r = 0)
    (ha : ∀ b, upperForm b x = upperValue b → upperForm b d = 0) : d = 0 := by
  by_contra hd
  obtain ⟨t, ht, hp, hn⟩ := preserve_feasible hx hr ha
  have hpos : 0 < objective (t • d) := objective_pos (smul_ne_zero ht.ne' hd)
  have h₁ : objective (x + t • d) ≤ objective x := hm hp
  have h₂ : objective (x - t • d) ≤ objective x := hm hn
  linarith [objective_add_sub x (t • d)]

private theorem rows_independent : LinearIndependent ℝ rowLinear := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  let j : Cell := ⟨3*r.val, by omega⟩
  let e : Table := Pi.single j 1
  have he (s : Row) : rowLinear s e = if s = r then 1 else 0 := by
    change rowSum e s = _
    rw [rowSum, sum_eq_single j]
    · have hrow : inRow s j = true ↔ s = r := by
        change (j.val / 3 == s.val) = true ↔ s = r
        have hj : j.val / 3 = r.val := by dsimp [j]; omega
        rw [beq_iff_eq, hj]
        exact ⟨fun h => Fin.ext h.symm, fun h => congrArg Fin.val h.symm⟩
      simp [e, hrow]
    · intro k _ hk
      simp [e, Pi.single_eq_of_ne hk]
    · simp
  have h := LinearMap.congr_fun hc e
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, he, mul_ite,
    mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, LinearMap.zero_apply] at h
  exact h

private theorem max_has_six_boundaries {x : Table} (hx : Feasible x)
    (hm : IsMaxOn objective {x : Table | Feasible x} x) :
    ∃ s : Finset Boundary, s.card = 6 ∧
      (∀ b ∈ s, boundarySum x b = (boundaryValue b : ℝ)) ∧
      (∀ y : Table, (∀ r, rowSum y r = 4) →
        (∀ b ∈ s, boundarySum y b = (boundaryValue b : ℝ)) → y = x) := by
  classical
  let f : Row ⊕ Boundary → Module.Dual ℝ Table := Sum.elim rowLinear upperForm
  let rows : Set (Row ⊕ Boundary) := Set.range Sum.inl
  let tight : Set (Row ⊕ Boundary) := {j | j.elim (fun _ => True)
    (fun b => upperForm b x = upperValue b)}
  have hind : LinearIndepOn ℝ f rows := by
    have h := rows_independent
    let e : Row ≃ rows := Equiv.ofInjective Sum.inl Sum.inl_injective
    exact (linearIndependent_equiv e).mp h
  have hrt : rows ⊆ tight := by
    rintro _ ⟨r, rfl⟩
    trivial
  obtain ⟨basis, hbt, hrb, hspan, hli⟩ := exists_linearIndepOn_extension hind hrt
  let K := Submodule.span ℝ (f '' basis)
  have hzero (d : Table) (hd : ∀ j ∈ basis, f j d = 0) : d = 0 := by
    have hK : K ≤ LinearMap.ker (Module.Dual.eval ℝ Table d) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      exact hd j hj
    have hall (j) (hj : j ∈ tight) : f j d = 0 :=
      hK (hspan ⟨j, hj, rfl⟩)
    exact max_perturbation_zero hx hm
      (fun r => hall (Sum.inl r) trivial) (fun b hb => hall (Sum.inr b) hb)
  have hco : K.dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro d hd
    exact hzero d fun j hj => (Submodule.mem_dualCoannihilator d).mp hd
      (f j) (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq K
  rw [hco, finrank_bot, add_zero, Module.finrank_fin_fun] at hdim
  have hcards : Fintype.card basis = 9 := by
    have h := finrank_span_eq_card hli
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (f ∘ Subtype.val))) = _ at h
    rw [Set.range_comp, Subtype.range_coe] at h
    exact h.symm.trans hdim
  let s := (univ : Finset Boundary).filter fun b => Sum.inr b ∈ basis
  have hs (b : Boundary) : b ∈ s ↔ Sum.inr b ∈ basis := by simp [s]
  let e : Row ⊕ (↥s) ≃ basis :=
    { toFun := fun j => match j with
        | .inl r => ⟨.inl r, hrb ⟨r, rfl⟩⟩
        | .inr b => ⟨.inr b, (hs b).mp b.prop⟩
      invFun := fun ⟨j, hj⟩ => match j, hj with
        | .inl r, _ => .inl r
        | .inr b, hb => .inr ⟨b, (hs b).mpr hb⟩
      left_inv := by rintro (r | b) <;> rfl
      right_inv := by rintro ⟨r | b, hb⟩ <;> rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hcards] at hcard
  have hsum (b : Boundary) (hb : b ∈ s) :
      upperForm b x = upperValue b := hbt ((hs b).mp hb)
  have hraw (b : Boundary) (z : Table) :
      upperForm b z = upperValue b ↔ boundarySum z b = (boundaryValue b : ℝ) := by
    by_cases h : b.val < 9
    · simp [upperForm, upperValue, boundaryValue, boundaryLinear, h]
    · simp [upperForm, upperValue, boundaryLinear, h]
  refine ⟨s, by omega, fun b hb => (hraw b x).mp (hsum b hb), ?_⟩
  intro y hry hby
  apply sub_eq_zero.mp
  apply hzero
  intro j hj
  cases j with
  | inl r =>
    change rowLinear r (y-x) = 0
    rw [map_sub]
    change rowSum y r - rowSum x r = 0
    rw [hry, hx.1, sub_self]
  | inr b =>
    change upperForm b (y-x) = 0
    rw [map_sub, (hraw b y).mpr (hby b ((hs b).mpr hj)), hsum b ((hs b).mpr hj), sub_self]

private theorem row_actions_surjective :
    ∀ (i : Fin 108) (r : Row), ∃ s : Row, (actions[i]).row[s] = r := by
  decide +kernel

private theorem max_le_thirty {x : Table} (hx : Feasible x)
    (hm : IsMaxOn objective {x : Table | Feasible x} x) : objective x ≤ 30 := by
  classical
  obtain ⟨s, hcard, hactive, hunique⟩ := max_has_six_boundaries hx hm
  let l := (List.finRange 18).filter fun b => decide (b ∈ s)
  have hmem (b : Boundary) : b ∈ l ↔ b ∈ s := by simp [l]
  have hs : l.toFinset = s := by ext b; exact List.mem_toFinset.trans (hmem b)
  have hlen : l.length = 6 := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), hs, hcard]
  obtain ⟨cert, hcert, a, ha, heq⟩ :=
    six_mask_in_images (List.filter_sublist (p := fun b => decide (b ∈ s))) hlen
  have hmap (b : Boundary) : b ∈ (selected cert).map a.boundary.get ↔ b ∈ s := by
    rw [← testBit_maskOf, ← hmem, ← testBit_maskOf, ← heq]
    rfl
  obtain ⟨ci, hci, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp hcert)
  obtain ⟨ai, hai, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp ha)
  let a := actions[ai]
  let cert := certificates[ci]
  change ∀ b : Boundary, b ∈ (selected cert).map a.boundary.get ↔ b ∈ s at hmap
  have ha : ValidAction a := actions_valid ⟨ai, hai⟩
  have hc : ValidCertificate cert := certificates_valid ⟨ci, hci⟩
  let e : Cell ≃ Cell := Equiv.ofBijective a.cell.get
    ⟨ha.1, Finite.surjective_of_injective ha.1⟩
  let y := fun j => x (e j)
  have hr (z : Table) (r : Row) : rowSum (fun j => z (e j)) r = rowSum z a.row[r] := by
    apply Fintype.sum_equiv e
    intro j
    change (if inRow r j then z (e j) else 0) =
      (if inRow a.row[r] a.cell[j] then z (e j) else 0)
    rw [ha.2.2.1]
  have hb (z : Table) (b : Boundary) :
      boundarySum (fun j => z (e j)) b = boundarySum z a.boundary[b] := by
    apply Fintype.sum_equiv e
    intro j
    change (if onBoundary b j then z (e j) else 0) =
      (if onBoundary a.boundary[b] a.cell[j] then z (e j) else 0)
    rw [ha.2.2.2.1]
  have haImage (b : Boundary) : isActive cert b = true ↔ a.boundary[b] ∈ s := by
    rw [← hmap, List.mem_map]
    constructor
    · intro h
      exact ⟨b, by simp [selected, h], rfl⟩
    · rintro ⟨u, hu, h⟩
      have he := ha.2.1 u b h
      simpa [selected, he] using hu
  have hyr (r : Row) : rowSum y r = 4 := (hr x r).trans (hx.1 _)
  have hyb (b : Boundary) (h : isActive cert b = true) :
      boundarySum y b = (boundaryValue b : ℝ) := by
    rw [hb, hactive _ ((haImage b).mp h), ha.2.2.2.2]
  have hy0 (j : Cell) : 0 ≤ y j := feasible_nonneg hx _
  have hy6 (b : Boundary) (h : 9 ≤ b.val) : boundarySum y b ≤ 6 := by
    have hf := hx.2 a.boundary[b]
    have he6 : boundaryValue b = 6 := if_neg (not_lt.mpr h)
    have he : boundaryValue a.boundary[b] = 6 := (ha.2.2.2.2 b).trans he6
    have hon : ¬a.boundary[b].val < 9 := by
      intro h'
      rw [boundaryValue, if_pos h'] at he
      norm_num at he
    rw [hb]
    rw [upperForm, if_neg hon, upperValue, he] at hf
    exact hf
  have hyunique (z : Table) (hzr : ∀ r, rowSum z r = 4)
      (hzb : ∀ b, isActive cert b = true → boundarySum z b = (boundaryValue b : ℝ)) : z = y := by
    let w := fun j => z (e.symm j)
    have hw : (fun j => w (e j)) = z := by ext j; simp [w]
    have hr' (r : Row) : rowSum w r = 4 := by
      obtain ⟨r', hr'⟩ := row_actions_surjective ⟨ai, hai⟩ r
      change a.row[r'] = r at hr'
      rw [← hr', ← hr, hw, hzr]
    have hb' (b : Boundary) (hbs : b ∈ s) : boundarySum w b = (boundaryValue b : ℝ) := by
      obtain ⟨b', hb', h⟩ := List.mem_map.mp ((hmap b).mpr hbs)
      change a.boundary[b'] = b at h
      rw [← h, ← hb, hw, hzb b' (by simpa [selected] using hb'), ha.2.2.2.2]
    have h := hunique w hr' hb'
    funext j
    rw [← congrFun hw j, h]
  have hobj : objective y = objective x := e.sum_comp (fun j => x j ^ 2)
  rw [← hobj]
  let v := cert.numerator.get
  have hcastRow (r : Row) : rowSum (fun j => (v j : ℝ)) r = (↑(rowSum (R := ℤ) v r) : ℝ) := by
    simp only [rowSum, Int.cast_sum]
    congr 1
    ext j
    split <;> simp
  have hcastBoundary (b : Boundary) :
      boundarySum (fun j => (v j : ℝ)) b = (↑(boundarySum (R := ℤ) v b) : ℝ) := by
    simp only [boundarySum, Int.cast_sum]
    congr 1
    ext j
    split <;> simp
  by_cases hsing : cert.singular = true
  · simp only [ValidCertificate, hsing, if_true] at hc
    obtain ⟨⟨j, hj⟩, hrr, hbb⟩ := hc
    let d : Table := fun j => v j
    have hzero : y+d = y := by
      apply hyunique
      · intro r
        change rowLinear r (y+d) = 4
        rw [map_add]
        change rowSum y r + rowSum d r = 4
        rw [hyr, hcastRow, hrr, Int.cast_zero, add_zero]
      · intro b h
        change boundaryLinear b (y+d) = _
        rw [map_add]
        change boundarySum y b + boundarySum d b = _
        rw [hyb b h, hcastBoundary, hbb b h, Int.cast_zero, add_zero]
    have h := congrFun hzero j
    change y j + (v j : ℝ) = y j at h
    have hz : (v j : ℝ) = 0 := by linarith
    exact (hj (by exact_mod_cast hz)).elim
  · simp only [ValidCertificate, if_neg hsing] at hc
    obtain ⟨hpos, hrr, hbb, hcap⟩ := hc
    let d : ℝ := cert.denominator
    have hd : 0 < d := by dsimp [d]; exact_mod_cast hpos
    let z : Table := fun j => (v j : ℝ) / d
    have hz : z = d⁻¹ • fun j => (v j : ℝ) := by
      funext j
      simp [z, div_eq_mul_inv, mul_comm]
    have hrz (r : Row) : rowSum z r = (↑(rowSum (R := ℤ) v r) : ℝ) / d := by
      change rowLinear r z = _
      rw [hz, map_smul]
      change d⁻¹ * rowSum (fun j => (v j : ℝ)) r = _
      rw [hcastRow, mul_comm, ← div_eq_mul_inv]
    have hbz (b : Boundary) : boundarySum z b = (↑(boundarySum (R := ℤ) v b) : ℝ) / d := by
      change boundaryLinear b z = _
      rw [hz, map_smul]
      change d⁻¹ * boundarySum (fun j => (v j : ℝ)) b = _
      rw [hcastBoundary, mul_comm, ← div_eq_mul_inv]
    have hzy := hyunique z
      (fun r => by rw [hrz, hrr]; push_cast; exact mul_div_cancel_right₀ _ hd.ne')
      (fun b hb => by rw [hbz, hbb b hb]; push_cast; exact mul_div_cancel_right₀ _ hd.ne')
    have hv0 (j : Cell) : 0 ≤ v j := by
      have hj := hy0 j
      rw [← hzy] at hj
      have hh := (le_div_iff₀ hd).mp hj
      rw [zero_mul] at hh
      exact_mod_cast hh
    have hv6 (b : Boundary) (h : 9 ≤ b.val) : boundarySum v b ≤ 6*cert.denominator := by
      have h' := hy6 b h
      rw [← hzy, hbz] at h'
      have hh := (div_le_iff₀ hd).mp h'
      dsimp [d] at hh
      exact_mod_cast hh
    have hcapR : (∑ j, (v j : ℝ)^2) ≤ 30*d^2 := by
      dsimp [d]
      exact_mod_cast hcap hv0 hv6
    rw [← hzy]
    simp only [objective, z, div_pow, ← sum_div]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mpr hcapR

/-- For a three-by-three probability table with uniform row masses and
all nine non-row affine line masses at most one half, the purity is at most 5/24. -/
theorem purity_le (p : Table) (h0 : ∀ j, 0 ≤ p j)
    (hr : ∀ r, rowSum p r = 1/3)
    (hl : ∀ b : Boundary, 9 ≤ b.val → boundarySum p b ≤ 1/2) :
    ∑ j, p j^2 ≤ 5/24 := by
  let x : Table := (12 : ℝ) • p
  have hx : Feasible x := by
    constructor
    · intro r
      change rowLinear r ((12 : ℝ) • p) = 4
      rw [map_smul]
      change 12 * rowSum p r = 4
      rw [hr]
      norm_num
    · intro b
      by_cases h : b.val < 9
      · simp only [upperForm, upperValue, boundaryValue, LinearMap.neg_apply, h, if_true,
          Int.cast_zero]
        change -(boundarySum x b) ≤ 0
        rw [boundarySum_coordinate x h]
        change -((12 : ℝ) * p ⟨b.val, h⟩) ≤ 0
        exact neg_nonpos.mpr (mul_nonneg (by norm_num) (h0 _))
      · simp only [upperForm, upperValue, boundaryValue, h, if_false, Int.cast_ofNat]
        change boundaryLinear b ((12 : ℝ) • p) ≤ 6
        rw [map_smul]
        change 12 * boundarySum p b ≤ 6
        linarith [hl b (Nat.le_of_not_lt h)]
  have hcont : Continuous objective := by
    unfold objective
    fun_prop
  obtain ⟨m, hm, hmax⟩ := feasible_compact.exists_isMaxOn ⟨x, hx⟩ hcont.continuousOn
  have h := (show objective x ≤ objective m from hmax hx).trans (max_le_thirty hm hmax)
  have hscale : objective x = 144 * ∑ j, p j^2 := by
    simp only [objective, x, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    ext j
    ring
  rw [hscale] at h
  linarith

/-- The affine line purity bound is sharp. -/
theorem purity_attained :
    ∃ p : Table, (∀ j, 0 ≤ p j) ∧
      (∀ r, rowSum p r = 1/3) ∧
      (∀ b : Boundary, 9 ≤ b.val → boundarySum p b ≤ 1/2) ∧
      ∑ j, p j^2 = 5/24 := by
  let p : Table := ![3/12, 1/12, 0, 3/12, 1/12, 0, 0, 3/12, 1/12]
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [p]
  · intro r
    fin_cases r <;> norm_num [rowSum, inRow, Fin.sum_univ_succ, p]
  · intro b hb
    fin_cases b <;> (try norm_num at hb) <;>
      norm_num [boundarySum, onBoundary, Fin.sum_univ_succ, p]
  · norm_num [Fin.sum_univ_succ, p]

end AME113Results.LogicalLine
