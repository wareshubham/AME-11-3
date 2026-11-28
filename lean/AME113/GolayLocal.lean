import AME113.GolayData

/-!
# The local problem on an 81-point subspace

The six blocks of `GolayCode.lean` live in the four-dimensional subspace `X` of the message space
(local coordinates `Pt = Fin 4 → ZMod 3`, block vectors `ub b`, `wb b`). For a function `Q` on `X`
let `Lop Q b c = Q(c + u + w) - Q(c + u) - Q(c + w) + Q(c)` be its second difference along block `b`.

* `lattice` : if `x : Pt → ℝ` has integer second differences, then they are the second differences
  of an integer-valued function (the cokernel of `Lop` is torsion-free);
* `no_mod3` : there is no `Q : Pt → ZMod 3` whose second differences `Lop Q b c` are all nonzero.

Both proofs run through the certificates of `GolayData.lean`.
-/

open scoped BigOperators
open Finset

namespace OpenQuantumProblem35
namespace AME113

/-! ### The lattice step -/

/-- Signs of the corners in `Lop`. -/
def sgnL : Fin 4 → ℤ := ![1, -1, -1, 1]

lemma sgnL_sq : ∀ t, sgnL t * sgnL t = 1 := by decide

lemma Lop_real_eq_sum (x : Pt → ℝ) (b : Fin 6) (c : Pt) :
    Lop x b c = ∑ t : Fin 4, (sgnL t : ℝ) * x (cornerL b c t) := by
  simp [Lop, Fin.sum_univ_four, sgnL, cornerL]
  ring

/-- **Lattice step.** A real function on `X` with integer second differences has the same second
differences as an integer-valued function. -/
theorem lattice (x : Pt → ℝ) (hx : ∀ b c, ∃ n : ℤ, Lop x b c = n) :
    ∃ Q : Pt → ℤ, ∀ b c, Lop x b c = ((Lop Q b c : ℤ) : ℝ) := by
  set k : Pt → ℝ := fun c => ∑ f : Fin 17, x (pt (freeL f)) * (hL f (idx c) : ℝ) with hk
  have hLh : ∀ f b c, (hL f (idx (c + ub b + wb b)) : ℝ) - hL f (idx (c + ub b)) -
      hL f (idx (c + wb b)) + hL f (idx c) = 0 := by
    intro f b c
    have h := hL_ker f b (idx c)
    rw [pt_idx] at h
    have h' : ((Lop (fun c => hL f (idx c)) b c : ℤ) : ℝ) = 0 := by rw [h]; simp
    simpa [Lop] using h'
  have hLk : ∀ b c, Lop k b c = 0 := by
    intro b c
    simp only [Lop, hk]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro f _
    linear_combination x (pt (freeL f)) * hLh f b c
  set x' : Pt → ℝ := fun c => x c - k c with hx'
  have hLx' : ∀ b c, Lop x' b c = Lop x b c := by
    intro b c
    have := hLk b c
    simp only [Lop, hx'] at this ⊢
    linarith
  have hfree : ∀ f, x' (pt (freeL f)) = 0 := by
    intro f
    simp only [hx', hk, idx_pt, hL_free]
    simp
  have hint : ∀ r : ℕ, ∀ p : Fin 81, rankL p = r → ∃ n : ℤ, x' (pt p) = n := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro p hp
      by_cases h0 : rankL p = 0
      · obtain ⟨f, rfl⟩ := freeL_cover p h0
        exact ⟨0, by rw [hfree]; simp⟩
      · obtain ⟨hpiv, hlt⟩ := pivL_ok p (Nat.pos_of_ne_zero h0)
        rcases hpv : pivL p with ⟨b, base, t⟩
        rw [hpv] at hpiv hlt
        simp only at hpiv hlt
        set c := pt base
        have hother : ∀ t' : Fin 4, t' ≠ t → ∃ n : ℤ, x' (cornerL b c t') = n := by
          intro t' ht'
          have := ih _ (hp ▸ hlt t' ht') _ rfl
          rwa [pt_idx] at this
        choose! nn hnn using hother
        have hcorner : cornerL b c t = pt p := by rw [← hpiv, pt_idx]
        obtain ⟨n0, hn0⟩ := hx b c
        have hrow : ∑ t' : Fin 4, (sgnL t' : ℝ) * x' (cornerL b c t') = n0 := by
          rw [← Lop_real_eq_sum, hLx', hn0]
        rw [← add_sum_erase _ _ (mem_univ t)] at hrow
        have hrest : ∑ t' ∈ univ.erase t, (sgnL t' : ℝ) * x' (cornerL b c t') =
            ((∑ t' ∈ univ.erase t, sgnL t' * nn t' : ℤ) : ℝ) := by
          push_cast
          refine sum_congr rfl fun t' ht' => ?_
          rw [hnn t' (ne_of_mem_erase ht')]
        rw [hrest] at hrow
        refine ⟨sgnL t * (n0 - ∑ t' ∈ univ.erase t, sgnL t' * nn t'), ?_⟩
        rw [← hcorner]
        have hsq : (sgnL t : ℝ) * sgnL t = 1 := by exact_mod_cast sgnL_sq t
        push_cast at hrow ⊢
        linear_combination (sgnL t : ℝ) * hrow - x' (cornerL b c t) * hsq
  choose! Q hQ using fun p : Fin 81 => hint (rankL p) p rfl
  refine ⟨fun c => Q (idx c), fun b c => ?_⟩
  have hx'Q : ∀ c, x' c = (Q (idx c) : ℝ) := by
    intro c
    rw [← hQ (idx c), pt_idx]
  rw [← hLx', Lop, Lop, hx'Q, hx'Q, hx'Q, hx'Q]
  push_cast
  ring

/-! ### The problem over `ZMod 3` -/

/-- Second difference along two arbitrary directions. -/
def D2 (Q : Pt → ZMod 3) (v v' : Pt) (c : Pt) : ZMod 3 :=
  Q (c + v + v') - Q (c + v) - Q (c + v') + Q c

lemma D2_tel (Q : Pt → ZMod 3) (v v' c : Pt) :
    D2 Q v v' c + D2 Q v v' (c + v) + D2 Q v v' (c + v + v) = 0 := by
  have h3 : c + v + v + v = c := by
    rw [add_assoc, add_assoc, ← add_assoc v, three_add, add_zero]
  simp only [D2, h3]
  ring

lemma Lop_eq_D2 (Q : Pt → ZMod 3) (b : Fin 6) (c : Pt) : Lop Q b c = D2 Q (ub b) (wb b) c := rfl

lemma Lop_eq_D2_swap (Q : Pt → ZMod 3) (b : Fin 6) (c : Pt) :
    Lop Q b c = D2 Q (wb b) (ub b) c := by
  simp only [Lop, D2, add_right_comm c (wb b) (ub b)]
  ring

lemma eq_of_three_nonzero :
    ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 → a = b := by
  decide

/-- **Plane constancy.** If all second differences are nonzero, they are invariant under the
translations `ub b` and `wb b`. -/
lemma plane_const (Q : Pt → ZMod 3) (hQ : ∀ b c, Lop Q b c ≠ 0) (b : Fin 6) (c : Pt)
    (d : Fin 2) : Lop Q b (c + dirv b d) = Lop Q b c := by
  fin_cases d
  · have h := D2_tel Q (ub b) (wb b) c
    simp only [← Lop_eq_D2] at h
    exact (eq_of_three_nonzero _ _ _ (hQ b c) (hQ b _) (hQ b _) h).symm
  · have h := D2_tel Q (wb b) (ub b) c
    simp only [← Lop_eq_D2_swap] at h
    exact (eq_of_three_nonzero _ _ _ (hQ b c) (hQ b _) (hQ b _) h).symm

lemma Lop_dir_sub (D : Pt → ZMod 3) (b : Fin 6) (c : Pt) (d : Fin 2) :
    Lop D b (c + dirv b d) - Lop D b c = ∑ t : Fin 6, coefM d t * D (cornerM b c d t) := by
  fin_cases d
  · simp [Lop, dirv, cornerM, coefM, Fin.sum_univ_six]
    ring
  · have h : c + wb b + ub b = c + ub b + wb b := add_right_comm _ _ _
    simp [Lop, dirv, cornerM, coefM, Fin.sum_univ_six, h]
    ring

lemma coefM_ne : ∀ d t, coefM d t ≠ 0 := by decide

lemma mul_eq_zero_aux : ∀ a x : ZMod 3, a ≠ 0 → a * x = 0 → x = 0 := by decide

lemma relVal_add (j : Fin 3) (v v' : Fin 6 → ZMod 3) :
    relVal j (v + v') = relVal j v + relVal j v' := by
  unfold relVal
  split_ifs <;> simp only [Pi.add_apply] <;> ring

lemma relVal_smul (j : Fin 3) (a : ZMod 3) (v : Fin 6 → ZMod 3) :
    relVal j (a • v) = a * relVal j v := by
  unfold relVal
  split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul] <;> ring

lemma relVal_zero (j : Fin 3) : relVal j 0 = 0 := by
  unfold relVal
  split_ifs <;> simp

lemma relVal_sum (j : Fin 3) (s : Finset (Fin 20)) (F : Fin 20 → Fin 6 → ZMod 3) :
    relVal j (∑ f ∈ s, F f) = ∑ f ∈ s, relVal j (F f) := by
  induction s using Finset.induction_on with
  | empty => simp [relVal_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, relVal_add, ih]

lemma rel_solve : ∀ a c d : ZMod 3, 2 * a + 2 * c + d = 0 → d = a + c := by decide

lemma rel_solve3 : ∀ a b c d : ZMod 3, 2 * a + 2 * b + 2 * c + d = 0 → d = a + b + c := by decide

lemma final_aux : ∀ a b c : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + c ≠ 0 → b + c ≠ 0 →
    a + b + c ≠ 0 → False := by
  decide

lemma Lop_sum (F : Fin 20 → Pt → ZMod 3) (b : Fin 6) (c : Pt) :
    Lop (fun z => ∑ f, F f z) b c = ∑ f, Lop (F f) b c := by
  simp only [Lop, sum_add_distrib, sum_sub_distrib]

lemma Lop_sub (Q R : Pt → ZMod 3) (b : Fin 6) (c : Pt) :
    Lop (fun z => Q z - R z) b c = Lop Q b c - Lop R b c := by
  simp only [Lop]
  ring

lemma Lop_mul (a : ZMod 3) (Q : Pt → ZMod 3) (b : Fin 6) (c : Pt) :
    Lop (fun z => a * Q z) b c = a * Lop Q b c := by
  simp only [Lop]
  ring

/-- **The problem over `ZMod 3` has no solution.** No function on the 81 points of `X` has all its
second differences along the six blocks nonzero. -/
theorem no_mod3 (Q : Pt → ZMod 3) : ¬ ∀ b c, Lop Q b c ≠ 0 := by
  intro hQ
  set y : Fin 20 → ZMod 3 := fun f => Q (pt (freeM f)) with hy
  set W : Fin 20 → Pt → ZMod 3 := fun f c => WM f (idx c) with hW
  set D : Pt → ZMod 3 := fun c => Q c - ∑ f, y f * W f c with hD
  have hLD : ∀ b c, Lop D b c = Lop Q b c - ∑ f, y f * Lop (W f) b c := by
    intro b c
    rw [hD, Lop_sub, Lop_sum]
    simp only [Lop_mul]
  have hDfree : ∀ f, D (pt (freeM f)) = 0 := by
    intro f
    simp only [hD, hW, hy, idx_pt, WM_free]
    simp
  have hDzero : ∀ r : ℕ, ∀ p : Fin 81, rankM p = r → D (pt p) = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro p hp
      by_cases h0 : rankM p = 0
      · obtain ⟨f, rfl⟩ := freeM_cover p h0
        exact hDfree f
      · have hpos := Nat.pos_of_ne_zero h0
        obtain ⟨hpiv, hlt⟩ := pivM_ok p hpos
        have hWrow := fun f => WM_rows f p hpos
        rcases hpv : pivM p with ⟨b, base, d, t⟩
        rw [hpv] at hpiv hlt hWrow
        simp only at hpiv hlt hWrow
        set c := pt base
        have hrowD : Lop D b (c + dirv b d) - Lop D b c = 0 := by
          rw [hLD, hLD, plane_const Q hQ b c d]
          have : ∀ f, Lop (W f) b (c + dirv b d) = Lop (W f) b c := hWrow
          simp only [this]
          ring
        rw [Lop_dir_sub] at hrowD
        rw [← add_sum_erase _ _ (mem_univ t)] at hrowD
        have hrest : ∑ t' ∈ univ.erase t, coefM d t' * D (cornerM b c d t') = 0 := by
          apply sum_eq_zero
          intro t' ht'
          have := ih _ (hp ▸ hlt t' (ne_of_mem_erase ht')) _ rfl
          rw [pt_idx] at this
          rw [this, mul_zero]
        rw [hrest, add_zero] at hrowD
        have hcorner : cornerM b c d t = pt p := by rw [← hpiv, pt_idx]
        rw [← hcorner]
        exact mul_eq_zero_aux _ _ (coefM_ne d t) hrowD
  have hQdec : ∀ c, Q c = ∑ f, y f * W f c := by
    intro c
    have := hDzero _ (idx c) rfl
    rw [pt_idx] at this
    exact sub_eq_zero.1 this
  have hval : (fun b => Lop Q b 0) = ∑ f, y f • (fun b => Lop (W f) b 0) := by
    funext b
    have hQ' : Q = fun z => ∑ f, y f * W f z := funext hQdec
    rw [hQ', Lop_sum]
    simp only [Lop_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrel : ∀ j, relVal j (fun b => Lop Q b 0) = 0 := by
    intro j
    rw [hval, relVal_sum]
    apply sum_eq_zero
    intro f _
    rw [relVal_smul, WM_rel, mul_zero]
  have h0 := hrel 0
  have h1 := hrel 1
  have h2 := hrel 2
  simp only [relVal] at h0 h1 h2
  norm_num at h0 h1 h2
  have h3 := hQ 3 0
  have h4 := hQ 4 0
  have h5 := hQ 5 0
  rw [rel_solve _ _ _ h0] at h3
  rw [rel_solve _ _ _ h1] at h4
  rw [rel_solve3 _ _ _ _ h2] at h5
  exact final_aux _ _ _ (hQ 0 0) (hQ 1 0) (hQ 2 0) h3 h4 h5

end AME113
end OpenQuantumProblem35
