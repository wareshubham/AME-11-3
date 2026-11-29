import AME113Results.ConditionalWeights
import AME113.Marginals
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Coset.Card

namespace AME113Results

open scoped BigOperators Matrix
open Finset OpenQuantumProblem35

/-- A finite Hermitian idempotent in matrix form. -/
def IsOrthogonalProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

private lemma projection_sum_row_norm {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) (x : ι) :
    ∑ y, ‖P x y‖ ^ 2 = (P x x).re := by
  have hs (y : ι) : P y x = star (P x y) := by
    have h := congrFun (congrFun hP.1 y) x
    exact h.symm
  have hs' : (∑ y, P x y * star (P x y)) = P x x := by
    simp_rw [← hs]
    exact congrFun (congrFun hP.2 x) x
  change _ = _
  simp only [AME113.mul_star_self_eq, ← Complex.ofReal_sum] at hs'
  exact (congrArg Complex.re hs')

private lemma projection_row_zero {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) {x y : ι} (hx : P x x = 0) : P x y = 0 := by
  have h := projection_sum_row_norm hP x
  rw [hx, Complex.zero_re] at h
  have hz := (sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg ‖P x z‖).mp h y (mem_univ y)
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)

private lemma projection_row_one {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) {x y : ι} (hx : P x x = 1) (hxy : y ≠ x) : P x y = 0 := by
  classical
  have h := projection_sum_row_norm hP x
  rw [← sum_erase_add univ (fun y => ‖P x y‖^2) (mem_univ x), hx, Complex.one_re,
    norm_one, one_pow, add_eq_right] at h
  have hz := (sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg ‖P x z‖).mp h y
    (mem_erase.mpr ⟨hxy, mem_univ y⟩)
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz)

private lemma projector_trace_natural {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P * P = P) :
    ∃ n : ℕ, P.trace = (n : ℂ) := by
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin' * P.toLin' = P.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  exact ⟨Module.finrank ℂ (LinearMap.range P.toLin'), by
    simpa using ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace⟩

private lemma six_weights_half {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hlo : ∀ x, 0 ≤ q x) (hsum : ∑ x, q x = 3)
    (hpair : ∀ x y, x ≠ y → q x + q y ≤ 1)
    (h6 : (univ.filter fun x => 0 < q x).card = 6) :
    ∀ x, 0 < q x → q x = 1/2 := by
  classical
  let A := univ.filter fun x => 0 < q x
  have hA : ∑ x ∈ A, q x = 3 := by
    rw [← hsum]
    apply sum_subset (subset_univ _)
    intro x _ hx
    exact le_antisymm (le_of_not_gt fun hp => hx (mem_filter.mpr ⟨mem_univ _, hp⟩)) (hlo x)
  have hle (x : ι) (hx : x ∈ A) : q x ≤ 1/2 := by
    have h : (∑ y ∈ A.erase x, (q x + q y)) ≤ ∑ _y ∈ A.erase x, (1 : ℝ) :=
      sum_le_sum fun y hy => hpair x y (ne_of_mem_erase hy).symm
    have hsplit := sum_erase_add A q hx
    have hc : (A.erase x).card = 5 := by rw [card_erase_of_mem hx, h6]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at h
    rw [hc] at h
    rw [hA] at hsplit
    norm_num at h
    linarith
  have hzero : ∑ x ∈ A, (1/2 - q x) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hA, show A.card = 6 from h6]
    norm_num
  intro x hx
  have hf := (sum_eq_zero_iff_of_nonneg fun y hy => sub_nonneg.mpr (hle y hy)).mp hzero x
    (mem_filter.mpr ⟨mem_univ _, hx⟩)
  linarith

/-- If every nonzero syndrome shift has an orthogonal translate, six
stabilizer labels cannot support the conditional rank-three projection.
The input uses the basis-level properties of those translates. -/
theorem seven_le_support_of_orthogonal_shifts {G : Type*} [Fintype G] [AddCommGroup G]
    (hodd : Odd (Fintype.card G)) (P : Matrix G G ℂ) (hP : IsOrthogonalProjector P)
    (q : G → ℝ) (hdiag : ∀ x, P x x = (q x : ℂ))
    (hlo : ∀ x, 0 ≤ q x) (hhi : ∀ x, q x ≤ 1) (hsum : ∑ x, q x = 3)
    (hpair : ∀ x y, x ≠ y → q x + q y ≤ 1)
    (Q : G → Matrix G G ℂ)
    (hshift : ∀ d ≠ 0, IsOrthogonalProjector (Q d) ∧ IsOrthogonalProjector (P + Q d) ∧
      ∀ x, Q d x x = (q (x-d) : ℂ)) :
    7 ≤ (univ.filter fun x => 0 < q x).card := by
  classical
  let A := univ.filter fun x => 0 < q x
  have h6 := six_le_support_of_pair_bound q hlo hhi hsum hpair
  by_contra hn
  change ¬ 7 ≤ A.card at hn
  change 6 ≤ A.card at h6
  have hA : A.card = 6 := by omega
  have hhalf (x : G) (hx : 0 < q x) : q x = 1/2 := six_weights_half q hlo hsum hpair hA x hx
  have hzero (x : G) (hx : ¬ 0 < q x) : q x = 0 :=
    le_antisymm (le_of_not_gt hx) (hlo x)
  let H : AddSubgroup G :=
    { carrier := {d | ∀ x, 0 < q x ↔ 0 < q (x+d)}
      zero_mem' := fun x => by simp
      add_mem' := fun {a b} ha hb x => by
        simpa [add_assoc] using (ha x).trans (hb (x+a))
      neg_mem' := fun {a} ha x => by
        have h := (ha (x-a)).symm
        simpa [sub_eq_add_neg] using h }
  have hperiod {x y : G} (hxy : P x y ≠ 0) : y-x ∈ H := by
    by_cases hxe : x = y
    · simp [hxe]
    have hx : 0 < q x := by
      by_contra hn'
      exact hxy (projection_row_zero hP (by simp [hdiag, hzero x hn']))
    have hy : 0 < q y := by
      by_contra hn'
      have hrow := projection_row_zero hP (x := y) (y := x) (by simp [hdiag, hzero y hn'])
      have hherm := congrFun (congrFun hP.1 y) x
      change star (P x y) = P y x at hherm
      exact hxy (star_eq_zero.mp (hherm.trans hrow))
    change ∀ z, 0 < q z ↔ 0 < q (z+(y-x))
    intro z
    let d := x-z
    have hg₁ : x-d = z := by simp [d]
    have hg₂ : y-d = z+(y-x) := by dsimp [d]; abel
    suffices 0 < q (x-d) ↔ 0 < q (y-d) by rwa [hg₁, hg₂] at this
    by_cases hd : d = 0
    · simp [hd, hx, hy]
    obtain ⟨hQ, hsumP, hqd⟩ := hshift d hd
    constructor
    · intro hxd
      by_contra hyd
      have hdiag₁ : (P + Q d) x x = 1 := by
        simp [Matrix.add_apply, hdiag, hqd, hhalf x hx, hhalf _ hxd]
        norm_num
      have hR := projection_row_one hsumP hdiag₁ (fun he => hxe he.symm)
      have hQyx := projection_row_zero hQ (x := y) (y := x) (by simp [hqd, hzero _ hyd])
      have hQxy : Q d x y = 0 := by
        have hh := congrFun (congrFun hQ.1 y) x
        change star (Q d x y) = Q d y x at hh
        exact star_eq_zero.mp (hh.trans hQyx)
      exact hxy (by simpa [Matrix.add_apply, hQxy] using hR)
    · intro hyd
      by_contra hxd
      have hdiag₁ : (P + Q d) y y = 1 := by
        simp [Matrix.add_apply, hdiag, hqd, hhalf y hy, hhalf _ hyd]
        norm_num
      have hR := projection_row_one hsumP hdiag₁ hxe
      have hQxy := projection_row_zero hQ (x := x) (y := y) (by simp [hqd, hzero _ hxd])
      have hQyx : Q d y x = 0 := by
        have hh := congrFun (congrFun hQ.1 y) x
        change star (Q d x y) = Q d y x at hh
        simpa [hQxy] using hh.symm
      have hPyx : P y x = 0 := by simpa [Matrix.add_apply, hQyx] using hR
      have hh := congrFun (congrFun hP.1 y) x
      change star (P x y) = P y x at hh
      exact hxy (star_eq_zero.mp (hh.trans hPyx))
  obtain ⟨b, hb⟩ : A.Nonempty := card_pos.mp (by omega)
  have hb' : 0 < q b := (mem_filter.mp hb).2
  let B := {y : G // y-b ∈ H}
  let e : B ≃ H :=
    { toFun := fun y => ⟨y.val-b, y.property⟩
      invFun := fun d => ⟨d.val+b, by simp⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun d => Subtype.ext (by simp) }
  have hB : Odd (Fintype.card B) := by
    rw [Fintype.card_congr e]
    exact Odd.of_dvd_nat hodd (by simpa only [Nat.card_eq_fintype_card] using H.card_addSubgroup_dvd_card)
  let M : Matrix B B ℂ := P.submatrix Subtype.val Subtype.val
  have hM : M * M = M := by
    ext x y
    change (∑ j : B, P x.val j.val * P j.val y.val) = P x.val y.val
    have hu : (univ : Finset B) = (univ : Finset G).subtype (fun j => j-b ∈ H) := by
      ext j
      simp
    rw [hu, Finset.sum_subtype_eq_sum_filter (fun j : G => P x.val j * P j y.val)]
    have hsum' := congrFun (congrFun hP.2 x.val) y.val
    rw [Matrix.mul_apply] at hsum'
    rw [← hsum']
    refine sum_subset (subset_univ _) fun j _ hj => ?_
    have hz : P x.val j = 0 := by
      by_contra hn'
      have he := H.add_mem (hperiod hn') x.property
      have hf : (j-x.val)+(x.val-b) = j-b := by abel
      rw [hf] at he
      exact hj (mem_filter.mpr ⟨mem_univ _, he⟩)
    rw [hz, zero_mul]
  obtain ⟨n, hn⟩ := projector_trace_natural M hM
  have hm (j : B) : M j j = 1/2 := by
    have hmem : 0 < q j.val := by
      have hj := j.property
      change ∀ z, 0 < q z ↔ 0 < q (z+(j.val-b)) at hj
      simpa [add_comm b, sub_add_cancel] using (hj b).mp hb'
    change P j.val j.val = _
    rw [hdiag, hhalf _ hmem]
    norm_num
  have hn' : (Fintype.card B : ℂ) * (1/2) = (n : ℂ) := by
    simpa [Matrix.trace, Matrix.diag, hm, sum_const, nsmul_eq_mul] using hn
  have hEven : Fintype.card B = 2*n := by
    exact_mod_cast (show (Fintype.card B : ℂ) = 2 * (n : ℂ) by linear_combination 2*hn')
  obtain ⟨k, hk⟩ := hB
  omega

end AME113Results
