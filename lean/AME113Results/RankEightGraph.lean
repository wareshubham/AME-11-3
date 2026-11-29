import AME113.MaxModulus
import AME113Results.RankEightLogical
import AME113Results.SectorDephasing
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace AME113Results.RankEight

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

set_option maxHeartbeats 900000

private abbrev V (n : ℕ) := Fin n → Trit

private def shifts {n : ℕ} (u : PauliLabel n) : V n := fun i => (u i).1

private def phases {n : ℕ} (u : PauliLabel n) : V n := fun i => (u i).2

private def label {n : ℕ} (x z : V n) : PauliLabel n := fun i => (x i, z i)

private theorem label_eta {n : ℕ} (u : PauliLabel n) : label (shifts u) (phases u) = u :=
  by funext i; exact Prod.eta _

private theorem label_add {n : ℕ} (x z x' z' : V n) :
    label (x+x') (z+z') = label x z + label x' z' := rfl

private def G : Matrix (Fin 11) (Fin 11) Trit := fun i j => (graph[i.val]!)[j.val]!

/-- The parity matrix consisting of the two recorded checks and one coordinate check. -/
def parityMatrix (c : Coordinate) : Matrix (Fin 3) (Fin 11) Trit :=
  fun k i => parity c k.val i.val

private def sectionCodes : Vector (Vector ℕ 3) 11 :=
  #v[#v[40824,40095,80190], #v[131220,59049,26244], #v[137781,59049,26244],
    #v[131220,59049,2187], #v[131220,59049,158193], #v[131220,59049,98658],
    #v[131220,59049,157545], #v[131220,59049,137808], #v[131220,59049,118107],
    #v[131220,59049,118101], #v[131220,59049,98416]]

private def sectionMatrix (c : Coordinate) : Matrix (Fin 11) (Fin 3) Trit :=
  fun i j => digit 11 sectionCodes[c][j] i.val

private theorem graph_symmetric : Gᵀ = G := by decide +kernel

private theorem parity_section_entries : ∀ (c : Coordinate) (i j : Fin 3),
    (parityMatrix c * sectionMatrix c) i j = (1 : Matrix (Fin 3) (Fin 3) Trit) i j := by
  intro c i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem parity_section (c : Coordinate) : parityMatrix c * sectionMatrix c = 1 :=
  Matrix.ext (parity_section_entries c)

private theorem parity_section_apply (c : Coordinate) (x : V 3) :
    parityMatrix c *ᵥ (sectionMatrix c *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, parity_section, Matrix.one_mulVec]

private theorem section_transpose_apply (c : Coordinate) (x : V 3) :
    (sectionMatrix c)ᵀ *ᵥ ((parityMatrix c)ᵀ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, parity_section, Matrix.transpose_one,
    Matrix.one_mulVec]

/-- The graph subcode is indexed by the shifts in the kernel of the three parity checks. -/
abbrev GraphKernel (c : Coordinate) := LinearMap.ker (parityMatrix c).mulVecLin

/-- The physical Weyl labels of the rank-eight recorded graph subcode. -/
def graphEigenlabel (c : Coordinate) (x : GraphKernel c) : PauliLabel 11 :=
  label x.val (G *ᵥ x.val)

private theorem commuting_label {n : ℕ} (x z x' z' : V n) :
    commutation (label x z) (label x' z') = x ⬝ᵥ z' - z ⬝ᵥ x' :=
  sum_sub_distrib _ _

private theorem graph_dot (x y : V 11) : x ⬝ᵥ (G *ᵥ y) = (G *ᵥ x) ⬝ᵥ y := by
  nth_rw 1 [← graph_symmetric]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem graph_commuting_test (c : Coordinate) (u : PauliLabel 11) (a : GraphKernel c) :
    commutation u (graphEigenlabel c a) =
      -((phases u - G *ᵥ (shifts u)) ⬝ᵥ a.val) := by
  nth_rw 1 [← label_eta u]
  rw [graphEigenlabel, commuting_label, graph_dot, sub_dotProduct]
  abel

private theorem phase_factorization (c : Coordinate) (r : V 11)
    (h : ∀ a : GraphKernel c, r ⬝ᵥ a.val = 0) :
    r = (parityMatrix c)ᵀ *ᵥ ((sectionMatrix c)ᵀ *ᵥ r) := by
  let P := parityMatrix c
  let S := sectionMatrix c
  have he (x : V 11) : r ⬝ᵥ x = ((Pᵀ *ᵥ (Sᵀ *ᵥ r)) ⬝ᵥ x) := by
    have hz : x - S *ᵥ (P *ᵥ x) ∈ GraphKernel c := by
      change P *ᵥ (x - S *ᵥ (P *ᵥ x)) = 0
      rw [← Matrix.mulVecLin_apply, map_sub, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
        parity_section_apply, sub_self]
    have hd := h ⟨x-S *ᵥ (P *ᵥ x), hz⟩
    change r ⬝ᵥ (x-S *ᵥ (P *ᵥ x)) = 0 at hd
    rw [dotProduct_sub] at hd
    rw [sub_eq_zero.mp hd, dotProduct_comm (Pᵀ *ᵥ (Sᵀ *ᵥ r)),
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm (Sᵀ *ᵥ r),
      Matrix.dotProduct_transpose_mulVec]
  funext i
  simpa using he (Pi.single i 1)

private def pack (c : Coordinate) (a : GraphKernel c) (u : PauliLabel 3) : PauliLabel 11 :=
  let x := a.val + sectionMatrix c *ᵥ phases u
  label x (G *ᵥ x + (parityMatrix c)ᵀ *ᵥ shifts u)

private def rep (c : Coordinate) (u : PauliLabel 3) : PauliLabel 11 := pack c 0 u

private theorem phase_pack (c : Coordinate) (a : GraphKernel c) (u : PauliLabel 3) :
    phases (pack c a u) - G *ᵥ (shifts (pack c a u)) =
      (parityMatrix c)ᵀ *ᵥ shifts u := by
  let x := a.val + sectionMatrix c *ᵥ phases u
  change (G *ᵥ x) + ((parityMatrix c)ᵀ *ᵥ shifts u) - (G *ᵥ x) = _
  rw [add_comm (G *ᵥ x), add_sub_cancel_right]

private theorem syndrome_pack (c : Coordinate) (a : GraphKernel c) (u : PauliLabel 3) :
    parityMatrix c *ᵥ shifts (pack c a u) = phases u := by
  have ha : parityMatrix c *ᵥ a.val = 0 := a.property
  change parityMatrix c *ᵥ (a.val + sectionMatrix c *ᵥ phases u) = _
  rw [Matrix.mulVec_add, ha, zero_add, parity_section_apply]

private theorem pack_central (c : Coordinate) (a : GraphKernel c) (u : PauliLabel 3)
    (b : GraphKernel c) : commutation (pack c a u) (graphEigenlabel c b) = 0 := by
  have hb : parityMatrix c *ᵥ b.val = 0 := b.property
  rw [graph_commuting_test, phase_pack, dotProduct_comm, Matrix.dotProduct_transpose_mulVec,
    hb, dotProduct_zero, neg_zero]

private theorem pack_eq_rep_add (c : Coordinate) (a : GraphKernel c) (u : PauliLabel 3) :
    pack c a u = rep c u + graphEigenlabel c a := by
  simp only [pack, rep, graphEigenlabel, Submodule.coe_zero, zero_add, ← label_add]
  rw [add_comm _ a.val, Matrix.mulVec_add]
  congr 1
  abel

private def kernelResidue (c : Coordinate) (x : V 11) : GraphKernel c :=
  ⟨x - sectionMatrix c *ᵥ (parityMatrix c *ᵥ x), by
    change parityMatrix c *ᵥ (x - sectionMatrix c *ᵥ (parityMatrix c *ᵥ x)) = 0
    rw [Matrix.mulVec_sub, parity_section_apply, sub_self]⟩

private def splitShift (c : Coordinate) : GraphKernel c × V 3 ≃ V 11 where
  toFun au := au.1.val + sectionMatrix c *ᵥ au.2
  invFun x := (kernelResidue c x, parityMatrix c *ᵥ x)
  left_inv := by
    rintro ⟨a,u⟩
    have ha : parityMatrix c *ᵥ a.val = 0 := a.property
    have hu : parityMatrix c *ᵥ (a.val + sectionMatrix c *ᵥ u) = u := by
      rw [Matrix.mulVec_add, ha, parity_section_apply, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change a.val + sectionMatrix c *ᵥ u -
        sectionMatrix c *ᵥ (parityMatrix c *ᵥ (a.val + sectionMatrix c *ᵥ u)) = a.val
      rw [hu, add_sub_cancel_right]
    · exact hu
  right_inv x := by
    change (x - _) + _ = x
    exact sub_add_cancel _ _

private noncomputable def unpack (c : Coordinate) (w : CentralizingLabel (graphEigenlabel c)) :
    GraphKernel c × PauliLabel 3 :=
  let x := shifts w.val
  let z := phases w.val - G *ᵥ x
  (kernelResidue c x, label ((sectionMatrix c)ᵀ *ᵥ z) (parityMatrix c *ᵥ x))

private theorem central_phase (c : Coordinate) (w : CentralizingLabel (graphEigenlabel c)) :
    phases w.val - G *ᵥ shifts w.val =
      (parityMatrix c)ᵀ *ᵥ ((sectionMatrix c)ᵀ *ᵥ (phases w.val - G *ᵥ shifts w.val)) := by
  apply phase_factorization
  intro a
  have hh := w.property a
  rw [graph_commuting_test, neg_eq_zero] at hh
  exact hh

private noncomputable def splitCentralizer (c : Coordinate) :
    GraphKernel c × PauliLabel 3 ≃ CentralizingLabel (graphEigenlabel c) where
  toFun au := ⟨pack c au.1 au.2, pack_central c au.1 au.2⟩
  invFun := unpack c
  left_inv := by
    rintro ⟨a,u⟩
    apply Prod.ext
    · apply Subtype.ext
      change a.val + sectionMatrix c *ᵥ phases u -
        sectionMatrix c *ᵥ (parityMatrix c *ᵥ shifts (pack c a u)) = a.val
      rw [syndrome_pack, add_sub_cancel_right]
    · change label ((sectionMatrix c)ᵀ *ᵥ
        (phases (pack c a u) - G *ᵥ shifts (pack c a u)))
        (parityMatrix c *ᵥ shifts (pack c a u)) = u
      rw [phase_pack, section_transpose_apply, syndrome_pack, label_eta]
  right_inv w := by
    apply Subtype.ext
    have hx : (kernelResidue c (shifts w.val)).val +
        sectionMatrix c *ᵥ (parityMatrix c *ᵥ shifts w.val) = shifts w.val :=
      sub_add_cancel _ _
    change label
      ((kernelResidue c (shifts w.val)).val + sectionMatrix c *ᵥ (parityMatrix c *ᵥ shifts w.val))
      (G *ᵥ ((kernelResidue c (shifts w.val)).val +
        sectionMatrix c *ᵥ (parityMatrix c *ᵥ shifts w.val)) +
        (parityMatrix c)ᵀ *ᵥ ((sectionMatrix c)ᵀ *ᵥ (phases w.val - G *ᵥ shifts w.val))) = w.val
    rw [hx, ← central_phase c w, add_comm, sub_add_cancel, label_eta]

private theorem commutation_shear (u v : PauliLabel 11) :
    commutation u v =
      shifts u ⬝ᵥ (phases v - G *ᵥ shifts v) -
        (phases u - G *ᵥ shifts u) ⬝ᵥ shifts v := by
  nth_rw 1 [← label_eta u, ← label_eta v]
  rw [commuting_label, dotProduct_sub, sub_dotProduct, graph_dot]
  abel

private theorem pack_commutation (c : Coordinate) (a b : GraphKernel c)
    (u v : PauliLabel 3) : commutation (pack c a u) (pack c b v) = -commutation u v := by
  rw [commutation_shear, phase_pack, phase_pack,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm ((parityMatrix c)ᵀ *ᵥ shifts u),
    Matrix.dotProduct_transpose_mulVec, syndrome_pack, syndrome_pack]
  have he : commutation u v = shifts u ⬝ᵥ phases v - phases u ⬝ᵥ shifts v := by
    simpa only [label_eta] using commuting_label (shifts u) (phases u) (shifts v) (phases v)
  rw [he, dotProduct_comm (shifts v) (phases u), dotProduct_comm (shifts u) (phases v)]
  abel

private theorem rep_zero (c : Coordinate) : rep c 0 = 0 := by
  have hx : shifts (0 : PauliLabel 3) = 0 := rfl
  have hz : phases (0 : PauliLabel 3) = 0 := rfl
  simp only [rep, pack, Submodule.coe_zero, hx, hz, Matrix.mulVec_zero, zero_add]
  rfl

private theorem rep_neg (c : Coordinate) (u : PauliLabel 3) : rep c (-u) = -rep c u := by
  have hx : shifts (-u) = -shifts u := rfl
  have hz : phases (-u) = -phases u := rfl
  simp only [rep, pack, Submodule.coe_zero, zero_add, hx, hz, Matrix.mulVec_neg, ← neg_add]
  rfl

private theorem sum_list_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

private def wordShift (word : ℕ) : V 11 := fun i => digit 11 word i.val

private theorem syndrome_word (c : Coordinate) (word : ℕ) (k : Fin 3) :
    (parityMatrix c *ᵥ wordShift word) k = (syndromeDigit c word k.val : Trit) := by
  rw [syndromeDigit, ZMod.natCast_mod, sum_list_range, ← Fin.sum_univ_eq_sum_range]
  push_cast
  change (∑ i : Fin 11, (parity c k.val i.val : Trit) * (digit 11 word i.val : Trit)) = _
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem phase_word (c : Coordinate) (u : Direction) (word : ℕ) (i : Fin 11) :
    (G *ᵥ wordShift word + (parityMatrix c)ᵀ *ᵥ shifts (logicalLabel u)) i =
      (phaseDigit c u word i.val : Trit) := by
  rw [phaseDigit, ZMod.natCast_mod, Nat.cast_add, sum_list_range, sum_list_range,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [← graph_symmetric]
  change (∑ j : Fin 11, ((graph[j.val]!)[i.val]! : Trit) * (digit 11 word j.val : Trit)) +
      (∑ k : Fin 3, (parity c k.val i.val : Trit) * (directionDigit u k.val : Trit)) = _
  congr 1
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  · exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem word_in_coset (c : Coordinate) (u : Direction) (word : ℕ)
    (hw : IsLowWeightRepresentative c u word) :
    ∃ a : GraphKernel c, pack c a (logicalLabel u) = physicalLabel c u word := by
  let x := wordShift word
  let a := kernelResidue c x
  have hs : parityMatrix c *ᵥ x = phases (logicalLabel u) := by
    funext k
    rw [syndrome_word, hw.2.2 k]
    rfl
  have hx : a.val + sectionMatrix c *ᵥ phases (logicalLabel u) = x := by
    rw [← hs]
    exact sub_add_cancel _ _
  refine ⟨a, ?_⟩
  change label (a.val + sectionMatrix c *ᵥ phases (logicalLabel u))
    (G *ᵥ (a.val + sectionMatrix c *ᵥ phases (logicalLabel u)) +
      (parityMatrix c)ᵀ *ᵥ shifts (logicalLabel u)) = _
  rw [hx]
  funext i
  exact Prod.ext rfl (phase_word c u word i)

private theorem pack_logical_ne_zero (c : Coordinate) (a : GraphKernel c) (u : Direction) :
    pack c a (logicalLabel u) ≠ 0 := by
  intro h
  have he : splitCentralizer c (a, logicalLabel u) = splitCentralizer c (0, 0) :=
    Subtype.ext (h.trans (rep_zero c).symm)
  exact logicalLabel_ne_zero u (congrArg Prod.snd ((splitCentralizer c).injective he))

/-- Each recorded rank-eight graph subcode excludes an eleven-qutrit AME
state from all of its joint Weyl eigenspaces. The eigenvalues are arbitrary. -/
theorem no_graph_sector_ame (c : Coordinate) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (heigen : ∀ a : GraphKernel c, ∃ eigenvalue : ℂ,
      weylMatrix ζ (graphEigenlabel c a) *ᵥ (ψ : Config 11 3 → ℂ) =
        eigenvalue • (ψ : Config 11 3 → ℂ)) : False := by
  classical
  let _ : Fintype (GraphKernel c) := Fintype.ofFinite _
  have hnorm := AME113.sum_normSq_eq_one hψ
  let p (u : PauliLabel 3) := ‖expectation ψ (weylMatrix ζ (rep c u))‖^2
  have h0 : p 0 = 1 := by
    dsimp [p]
    rw [rep_zero, weyl_expectation_identity, hnorm]
    norm_num
  have hneg (u : PauliLabel 3) : p (-u) = p u := by
    simp only [p, rep_neg, weyl_expectation_norm_neg hζ.pow_eq_one]
  have hcard : Fintype.card (GraphKernel c) * Fintype.card (Config 3 3) =
      Fintype.card (Config 11 3) := by
    have h := Fintype.card_congr (splitShift c)
    simpa [V, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] using h
  have hd (v : PauliLabel 3) :
      3 * (∑ u : PauliLabel 3 with commutation u v = 0, p u) = 27 * (1 + 2*p v) := by
    have he (a : GraphKernel c) (u v : PauliLabel 3) :
        commutation (splitCentralizer c (a,u)).val (rep c v) = 0 ↔ commutation u v = 0 := by
      change commutation (pack c a u) (pack c 0 v) = 0 ↔ commutation u v = 0
      rw [pack_commutation, neg_eq_zero]
    have h := sector_commuting_expectation_sum hζ ψ hnorm (graphEigenlabel c) (rep c) heigen
      (splitCentralizer c) (pack_eq_rep_add c) he hcard v
    norm_num [Fintype.card_fun] at h
    exact h
  refine no_solution c (p ∘ logicalLabel) (satisfies_dephasing_of_label_sums p h0 hneg hd) ?_
  intro u word hword
  obtain ⟨a, ha⟩ := word_in_coset c u word hword
  have hn : physicalLabel c u word ≠ 0 := by rw [← ha]; exact pack_logical_ne_zero c a u
  have hw : pauliWeight (physicalLabel c u word) ≤ 5 := by
    rw [physicalLabel_weight]
    exact hword.2.1
  have hz := ame_weyl_expectation_zero hψ hζ hn hw
  have hSame := pack_eq_rep_add c a (logicalLabel u)
  obtain ⟨eigenvalue, hEig⟩ := heigen a
  have h := weyl_expectation_norm_add_eigenlabel hζ.pow_eq_one ψ hnorm
    (rep c (logicalLabel u)) (graphEigenlabel c a) hEig
  rw [← hSame, ha, hz, norm_zero] at h
  change ‖expectation ψ (weylMatrix ζ (rep c (logicalLabel u)))‖^2 = 0
  rw [← h, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end AME113Results.RankEight
