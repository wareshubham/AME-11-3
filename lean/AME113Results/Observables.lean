import AME113.Marginals
import AME113Results.Pauli
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The operator form of the five-site AME constraints. -/

namespace AME113Results

open OpenQuantumProblem35 Finset
open scoped BigOperators

/-- The quadratic expectation of a finite matrix in the amplitude convention of problem 35. -/
noncomputable def expectation {n : ℕ} (ψ : StateVector n 3)
    (M : Matrix (Config n 3) (Config n 3) ℂ) : ℂ :=
  ∑ x, ∑ y, star (ψ x) * M x y * ψ y

/-- Embed a five-site matrix at the first five coordinates after the given permutation. -/
noncomputable def embedFive (π : Equiv.Perm (Fin 11))
    (O : Matrix (Config 5 3) (Config 5 3) ℂ) : Matrix (Config 11 3) (Config 11 3) ℂ :=
  fun x y =>
    let u := (AME113.splitEquiv π).symm x
    let v := (AME113.splitEquiv π).symm y
    if u.2 = v.2 then O u.1 v.1 else 0

/-- In an AME state, any five-site observable has expectation given by its normalized trace. -/
theorem expectation_embedFive {ψ : StateVector 11 3} (hψ : IsAME ψ) (π : Equiv.Perm (Fin 11))
    (O : Matrix (Config 5 3) (Config 5 3) ℂ) :
    expectation ψ (embedFive π O) = (243 : ℂ)⁻¹ * Matrix.trace O := by
  classical
  unfold expectation
  rw [AME113.sum_split π]
  simp_rw [AME113.sum_split π (fun y => star (ψ _) * embedFive π O _ y * ψ y)]
  simp only [embedFive, Equiv.symm_apply_apply]
  calc
    _ = ∑ a : Config 5 3, ∑ b : Config 5 3, O a b *
        ∑ z : Config 6 3, ψ (AME113.splitEquiv π (b,z)) * star (ψ (AME113.splitEquiv π (a,z))) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single z]
      · rw [if_pos rfl]
        ring
      · intro w _ hw
        rw [if_neg hw.symm, mul_zero, zero_mul]
      · simp
    _ = _ := by
      simp_rw [AME113.ame_entry hψ]
      simp only [mul_ite, mul_zero, Matrix.trace]
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a]
      · simp [Matrix.diag, mul_comm]
      · intro b _ hba
        rw [if_neg hba]
      · simp

private def tritOf (a : Fin 3) : Trit := a.val

/-- Single-site Weyl entries with shifts written in the computational basis. -/
noncomputable def localWeyl (ζ : ℂ) (v : Trit × Trit) (a b : Fin 3) : ℂ :=
  if tritOf a = tritOf b + v.1 then ζ ^ (v.2 * tritOf b).val else 0

/-- The physical tensor product of the single-site Weyl matrices. -/
noncomputable def weylMatrix {n : ℕ} (ζ : ℂ) (v : PauliLabel n) :
    Matrix (Config n 3) (Config n 3) ℂ :=
  fun x y => ∏ i, localWeyl ζ (v i) (x i) (y i)

/-- The word-level compatibility condition in the labeled one-site branch model. -/
def LabeledConditionalBranchesFeasible : Prop :=
  ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ∃ u : Fin 3 → StateVector 10 3,
    (∀ i j, ∑ x : Config 10 3, star (u i x) * u j x = if i = j then 1 else 0) ∧
    (∀ v : PauliLabel 10, v ≠ 0 → pauliWeight v ≤ 4 → ∀ i j,
      (∑ x : Config 10 3, ∑ y : Config 10 3, star (u i x) * weylMatrix ζ v x y * u j y) = 0) ∧
    (∀ v : PauliLabel 10, v ≠ 0 → pauliWeight v ≤ 5 →
      ∑ i : Fin 3, expectation (u i) (weylMatrix ζ v) = 0)


private lemma tritOf_injective : Function.Injective tritOf := by
  intro a b h
  apply Fin.ext
  simpa [tritOf, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
    congrArg ZMod.val h

lemma localWeyl_zero (ζ : ℂ) (a b : Fin 3) :
    localWeyl ζ 0 a b = if a = b then 1 else 0 := by
  simp [localWeyl, tritOf_injective.eq_iff]

private lemma cube_cycle {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) : 1 + ζ + ζ ^ 2 = 0 := by
  have hh : (ζ - 1) * (1 + ζ + ζ^2) = 0 := by
    calc
      _ = ζ^3 - 1 := by ring
      _ = 0 := by rw [hζ.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))

lemma localWeyl_trace_zero {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {v : Trit × Trit}
    (hv : v ≠ 0) : ∑ a : Fin 3, localWeyl ζ v a a = 0 := by
  obtain ⟨x,z⟩ := v
  by_cases hx : x = 0
  · subst x
    have hz : z ≠ 0 := fun hh => hv (Prod.ext rfl hh)
    have hcases : ∀ t : Trit, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases hcases z with h | h | h
    · exact (hz h).elim
    · subst z
      simpa [localWeyl, Fin.sum_univ_succ, tritOf, add_assoc] using cube_cycle hζ
    · subst z
      have hh := cube_cycle hζ
      have he : ∑ a : Fin 3, localWeyl ζ (0, 2) a a = 1 + (ζ ^ 2 + ζ) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
        change ζ ^ 0 + (ζ ^ 2 + (ζ ^ 1 + 0)) = _
        simp
      rw [he]
      linear_combination hh
  · apply sum_eq_zero
    intro a _
    have hne : tritOf a ≠ tritOf a + x := fun h => hx (by
      have hh := congrArg (fun y : Trit => y - tritOf a) h
      simpa [add_sub_cancel_left] using hh.symm)
    exact if_neg hne

/-- A tensor-product Weyl operator has zero trace as soon as one label is nonzero. -/
theorem weyl_trace_zero {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {v : PauliLabel n}
    (hv : v ≠ 0) : Matrix.trace (weylMatrix ζ v) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hv (funext hn)
  change (∑ a : Config n 3, ∏ j, localWeyl ζ (v j) (a j) (a j)) = 0
  rw [← Fintype.prod_sum (fun j (t : Fin 3) => localWeyl ζ (v j) t t)]
  exact prod_eq_zero (mem_univ i) (localWeyl_trace_zero hζ hi)

private def rowLabel (π : Equiv.Perm (Fin 11)) (v : PauliLabel 11) : PauliLabel 5 :=
  fun j => v (π.symm (leftIndex (by norm_num : 5 ≤ 11) j))

private def columnLabel (π : Equiv.Perm (Fin 11)) (v : PauliLabel 11) : PauliLabel 6 :=
  fun j => v (π.symm (rightIndex (by norm_num : 5 ≤ 11) j))

private lemma weyl_factor (ζ : ℂ) (v : PauliLabel 11) (π : Equiv.Perm (Fin 11))
    (a b : Config 5 3) (z w : Config 6 3) :
    weylMatrix ζ v (AME113.splitEquiv π (a,z)) (AME113.splitEquiv π (b,w)) =
      weylMatrix ζ (rowLabel π v) a b * weylMatrix ζ (columnLabel π v) z w := by
  classical
  change (∏ i : Fin 11, localWeyl ζ (v i) (AME113.splitEquiv π (a,z) i)
    (AME113.splitEquiv π (b,w) i)) = _
  rw [← π.symm.prod_comp (fun i => localWeyl ζ (v i) (AME113.splitEquiv π (a,z) i)
    (AME113.splitEquiv π (b,w) i))]
  rw [Fin.prod_univ_add (a := 5) (b := 6)]
  congr 1
  · apply prod_congr rfl
    intro i _
    change localWeyl ζ (v (π.symm (leftIndex (by norm_num : 5 ≤ 11) i)))
      (AME113.splitEquiv π (a,z) _) (AME113.splitEquiv π (b,w) _) =
      localWeyl ζ (rowLabel π v i) (a i) (b i)
    have hi : Fin.castAdd 6 i = leftIndex (by norm_num : 5 ≤ 11) i := rfl
    simp [rowLabel, AME113.splitEquiv_apply, permuteConfig, hi]
  · apply prod_congr rfl
    intro i _
    change localWeyl ζ (v (π.symm (rightIndex (by norm_num : 5 ≤ 11) i)))
      (AME113.splitEquiv π (a,z) _) (AME113.splitEquiv π (b,w) _) =
      localWeyl ζ (columnLabel π v i) (z i) (w i)
    have hi : Fin.natAdd 5 i = rightIndex (by norm_num : 5 ≤ 11) i := by
      apply Fin.ext
      simp [rightIndex, Nat.add_comm]
    simp [columnLabel, AME113.splitEquiv_apply, permuteConfig, hi]

private lemma weyl_zero (ζ : ℂ) {n : ℕ} (z w : Config n 3) :
    weylMatrix ζ 0 z w = if z = w then 1 else 0 := by
  classical
  change (∏ i, localWeyl ζ (0 : Trit × Trit) (z i) (w i)) = _
  simp_rw [localWeyl_zero]
  by_cases h : z = w
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

/-- Every nonidentity physical Pauli of weight at most five has zero AME expectation. -/
theorem ame_weyl_expectation_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {v : PauliLabel 11} (hv : v ≠ 0)
    (hw : pauliWeight v ≤ 5) : expectation ψ (weylMatrix ζ v) = 0 := by
  classical
  let S : Finset (Fin 11) := univ.filter fun i => v i ≠ 0
  have hS : S.card = pauliWeight v := by
    rw [pauliWeight, show S.card = ∑ _i ∈ S, (1 : ℕ) by simp, show S = _ from rfl, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : v i = 0 <;> simp [h]
  obtain ⟨T, hST, hcard⟩ := Finset.exists_superset_card_eq (s := S)
    (n := 5) (hS ▸ hw) (by simp)
  obtain ⟨π, hπ⟩ := AME113.exists_perm_of_card_eq_five T hcard
  have htail : columnLabel π v = 0 := by
    funext i
    change v (π.symm (rightIndex (by norm_num : 5 ≤ 11) i)) = 0
    by_contra h
    have hp := (hπ _).2 (hST (mem_filter.mpr ⟨mem_univ _, h⟩))
    simp [rightIndex] at hp
  have hrow : rowLabel π v ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hp := (hπ _).2 (hST (mem_filter.mpr ⟨mem_univ _, hi⟩))
    let j : Fin 5 := ⟨(π i).val, hp⟩
    have hj : leftIndex (by norm_num : 5 ≤ 11) j = π i := Fin.ext rfl
    have hh := congrFun h j
    apply hi
    simpa [rowLabel, hj] using hh
  have he : weylMatrix ζ v = embedFive π (weylMatrix ζ (rowLabel π v)) := by
    ext x y
    obtain ⟨⟨a,z⟩, rfl⟩ := (AME113.splitEquiv π).surjective x
    obtain ⟨⟨b,w⟩, rfl⟩ := (AME113.splitEquiv π).surjective y
    rw [weyl_factor, htail, weyl_zero]
    simp [embedFive]
  rw [he, expectation_embedFive hψ, weyl_trace_zero hζ hrow, mul_zero]

/-- The classification excludes an AME vector that has nonzero expectation
on every nonidentity label of a maximal commuting space. -/
theorem not_all_commuting_expectations_nonzero
    (hD : DanielsenDistanceBound) {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (L : Submodule Trit (PauliLabel 11)) (hdim : Module.finrank Trit L = 11)
    (hL : IsIsotropic L) :
    ¬ ∀ v ∈ L, v ≠ 0 → expectation ψ (weylMatrix ζ v) ≠ 0 := by
  intro hall
  obtain ⟨v, hvL, hv, hw⟩ := hD L hdim hL
  exact (hall v hvL hv) (ame_weyl_expectation_zero hψ hζ hv hw)

/-- The ternary additive character defined by a chosen complex cube root. -/
noncomputable def ternaryCharacter (ζ : ℂ) (t : Trit) : ℂ := ζ^t.val

theorem ternaryCharacter_add {ζ : ℂ} (hζ : ζ^3 = 1) (a b : Trit) :
    ternaryCharacter ζ (a+b) = ternaryCharacter ζ a * ternaryCharacter ζ b := by
  unfold ternaryCharacter
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]

@[simp] theorem ternaryCharacter_zero (ζ : ℂ) : ternaryCharacter ζ 0 = 1 := by
  simp [ternaryCharacter]

private theorem ternaryCharacter_sum {ι : Type*} {ζ : ℂ} (hζ : ζ^3 = 1)
    (s : Finset ι) (f : ι → Trit) :
    ternaryCharacter ζ (∑ i ∈ s, f i) = ∏ i ∈ s, ternaryCharacter ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, ternaryCharacter_add hζ, ih]

private theorem tritOf_surjective : Function.Surjective tritOf := by
  decide

/-- Identify computational labels with the ternary affine space. -/
noncomputable def configurationTrits (n : ℕ) : Config n 3 ≃ (Fin n → Trit) :=
  Equiv.piCongrRight fun _ => Equiv.ofBijective tritOf ⟨tritOf_injective, tritOf_surjective⟩

/-- The permutation of computational labels induced by a Weyl translation. -/
noncomputable def weylShift {n : ℕ} (u : PauliLabel n) : Equiv.Perm (Config n 3) :=
  (configurationTrits n).trans ((Equiv.addRight (fun i => (u i).1)).trans
    (configurationTrits n).symm)

theorem configurationTrits_weylShift {n : ℕ} (u : PauliLabel n) (x : Config n 3) :
    configurationTrits n (weylShift u x) = configurationTrits n x + fun i => (u i).1 := by
  simp [weylShift]

theorem weylMatrix_eq_monomial {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (x y : Config n 3) :
    weylMatrix ζ u x y = if x = weylShift u y then
      ternaryCharacter ζ (∑ i, (u i).2 * configurationTrits n y i) else 0 := by
  classical
  have hcoord (i : Fin n) : tritOf (weylShift u y i) = tritOf (y i) + (u i).1 :=
    congrFun (configurationTrits_weylShift u y) i
  by_cases h : x = weylShift u y
  · subst x
    simp only [weylMatrix, localWeyl, hcoord, if_true, ternaryCharacter_sum hζ]
    rfl
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    have hn : tritOf (x i) ≠ tritOf (y i) + (u i).1 := by
      rw [← hcoord]
      exact fun h => hi (tritOf_injective h)
    simp [localWeyl, hn]

private theorem localWeyl_mul {ζ : ℂ} (hζ : ζ^3 = 1) (u v : Trit × Trit) (a b : Fin 3) :
    ∑ k : Fin 3, localWeyl ζ u a k * localWeyl ζ v k b =
      ternaryCharacter ζ (u.2 * v.1) * localWeyl ζ (u + v) a b := by
  classical
  obtain ⟨k, hk⟩ := tritOf_surjective (tritOf b + v.1)
  rw [sum_eq_single k]
  · have hshift : tritOf k + u.1 = tritOf b + (u+v).1 := by
      rw [hk]
      simp only [Prod.fst_add]
      ring
    have hexp : u.2 * tritOf k + v.2 * tritOf b =
        u.2 * v.1 + (u+v).2 * tritOf b := by
      rw [hk]
      simp only [Prod.snd_add]
      ring
    unfold localWeyl
    rw [hshift, if_pos hk]
    split_ifs with h
    · change ternaryCharacter ζ _ * ternaryCharacter ζ _ =
        ternaryCharacter ζ _ * ternaryCharacter ζ _
      rw [← ternaryCharacter_add hζ, ← ternaryCharacter_add hζ, hexp]
    · rw [zero_mul, mul_zero]
  · intro l _ hne
    have hne' : tritOf l ≠ tritOf b + v.1 := fun h =>
      hne (tritOf_injective (h.trans hk.symm))
    simp [localWeyl, hne']
  · simp

/-- The phase in the product of two Weyl operators in the shift-then-phase convention. -/
def weylProductPhase {n : ℕ} (u v : PauliLabel n) : Trit := ∑ i, (u i).2 * (v i).1

theorem weyl_mul {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u v : PauliLabel n) :
    weylMatrix ζ u * weylMatrix ζ v =
      ternaryCharacter ζ (weylProductPhase u v) • weylMatrix ζ (u+v) := by
  classical
  ext a b
  change (∑ k : Config n 3, (∏ i, localWeyl ζ (u i) (a i) (k i)) *
    (∏ i, localWeyl ζ (v i) (k i) (b i))) =
    ternaryCharacter ζ (weylProductPhase u v) *
      ∏ i, localWeyl ζ (u i + v i) (a i) (b i)
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (t : Fin 3) =>
    localWeyl ζ (u i) (a i) t * localWeyl ζ (v i) t (b i))]
  simp_rw [localWeyl_mul hζ, prod_mul_distrib, weylProductPhase, ternaryCharacter_sum hζ]

theorem weyl_commutation {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u v : PauliLabel n) :
    weylMatrix ζ u * weylMatrix ζ v =
      ternaryCharacter ζ (-commutation u v) • (weylMatrix ζ v * weylMatrix ζ u) := by
  rw [weyl_mul hζ, weyl_mul hζ, ← mul_smul, ← ternaryCharacter_add hζ, add_comm v u]
  congr 2
  simp only [commutation, weylProductPhase, sum_sub_distrib, neg_sub]
  have hp : (∑ i, (v i).2 * (u i).1) = ∑ i, (u i).1 * (v i).2 := by
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hp, sub_add_cancel]

/-- The identity label acts as the identity matrix. -/
theorem weyl_identity {n : ℕ} (ζ : ℂ) : weylMatrix ζ (0 : PauliLabel n) = 1 := by
  classical
  ext a b
  rw [weyl_zero, Matrix.one_apply]

theorem ternaryCharacter_star {ζ : ℂ} (hζ : ζ^3 = 1) (t : Trit) :
    star (ternaryCharacter ζ t) = ternaryCharacter ζ (-t) := by
  have hn : ‖ternaryCharacter ζ t‖ = 1 := by
    rw [ternaryCharacter, norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ (by decide), one_pow]
  have hl : ternaryCharacter ζ t * star (ternaryCharacter ζ t) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hn]
    norm_num
  have hr : ternaryCharacter ζ t * ternaryCharacter ζ (-t) = 1 := by
    rw [← ternaryCharacter_add hζ, add_neg_cancel, ternaryCharacter_zero]
  exact mul_left_cancel₀ (fun h => by simp [h] at hl) (hl.trans hr.symm)

private theorem localWeyl_star {ζ : ℂ} (hζ : ζ^3 = 1) (u : Trit × Trit) (a b : Fin 3) :
    star (localWeyl ζ u b a) = ternaryCharacter ζ (u.2*u.1) * localWeyl ζ (-u) a b := by
  unfold localWeyl
  have hshift : tritOf b = tritOf a + u.1 ↔ tritOf a = tritOf b + (-u).1 := by
    rw [Prod.fst_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  by_cases h : tritOf a = tritOf b + (-u).1
  · rw [if_pos (hshift.mpr h), if_pos h]
    change star (ternaryCharacter ζ _) = ternaryCharacter ζ _ * ternaryCharacter ζ _
    rw [ternaryCharacter_star hζ, ← ternaryCharacter_add hζ]
    congr 1
    rw [h]
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  · rw [if_neg (h ∘ hshift.mp), if_neg h, star_zero, mul_zero]

/-- The adjoint of a Weyl operator is the opposite label with its conventional phase. -/
theorem weyl_conjTranspose {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1) (u : PauliLabel n) :
    (weylMatrix ζ u).conjTranspose =
      ternaryCharacter ζ (weylProductPhase u u) • weylMatrix ζ (-u) := by
  ext a b
  change star (∏ i, localWeyl ζ (u i) (b i) (a i)) =
    ternaryCharacter ζ (weylProductPhase u u) * ∏ i, localWeyl ζ (-(u i)) (a i) (b i)
  rw [star_prod]
  simp only [localWeyl_star hζ, prod_mul_distrib, weylProductPhase, ternaryCharacter_sum hζ]

/-- The Weyl operators are orthogonal for the Hilbert-Schmidt pairing. -/
theorem weyl_trace_orthogonal {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (u v : PauliLabel n) :
    Matrix.trace ((weylMatrix ζ u).conjTranspose * weylMatrix ζ v) =
      if u = v then (Fintype.card (Config n 3) : ℂ) else 0 := by
  classical
  rw [weyl_conjTranspose hζ.pow_eq_one, smul_mul_assoc, weyl_mul hζ.pow_eq_one,
    ← mul_smul, ← ternaryCharacter_add hζ.pow_eq_one]
  by_cases h : u = v
  · subst v
    have hphase : weylProductPhase u u + weylProductPhase (-u) u = 0 := by
      simp [weylProductPhase, Pi.neg_apply, Prod.snd_neg, neg_mul, sum_neg_distrib]
    simp [hphase, weyl_identity]
  · have hneg : -u + v ≠ 0 := by
      intro he
      have ht := congrArg (fun w : PauliLabel n => u + w) he
      apply h
      simpa [← add_assoc] using ht.symm
    rw [if_neg h, Matrix.trace_smul, weyl_trace_zero hζ hneg, smul_zero]

theorem ternaryCharacter_re {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (t : Trit) :
    (ternaryCharacter ζ t).re = if t = 0 then 1 else -1/2 := by
  by_cases h : t = 0
  · simp [h]
  · have hcases : ∀ t : Trit, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    have hs : ternaryCharacter ζ t + ternaryCharacter ζ (-t) = -1 := by
      have hcycle := cube_cycle hζ
      rcases hcases t with ht | ht | ht
      · exact (h ht).elim
      · subst t
        change ζ^1 + ζ^2 = -1
        linear_combination hcycle
      · subst t
        change ζ^2 + ζ^1 = -1
        linear_combination hcycle
    rw [← ternaryCharacter_star hζ.pow_eq_one] at hs
    have hr := congrArg Complex.re hs
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.neg_re,
      Complex.one_re] at hr
    rw [if_neg h]
    linarith

theorem weyl_conjTranspose_mul_self {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) : (weylMatrix ζ u).conjTranspose * weylMatrix ζ u = 1 := by
  rw [weyl_conjTranspose hζ, smul_mul_assoc, weyl_mul hζ,
    ← mul_smul, ← ternaryCharacter_add hζ, neg_add_cancel, weyl_identity]
  have hp : weylProductPhase u u + weylProductPhase (-u) u = 0 := by
    simp [weylProductPhase, Pi.neg_apply, Prod.snd_neg, neg_mul, sum_neg_distrib]
  simp [hp]

theorem weyl_adjoint_commutation {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u v : PauliLabel n) :
    (weylMatrix ζ u).conjTranspose * weylMatrix ζ v =
      ternaryCharacter ζ (commutation u v) • (weylMatrix ζ v * (weylMatrix ζ u).conjTranspose) := by
  have hneg : -commutation (-u) v = commutation u v := by
    unfold commutation
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [weyl_conjTranspose hζ, smul_mul_assoc, weyl_commutation hζ (-u) v, hneg,
    mul_smul_comm, ← mul_smul, ← mul_smul, mul_comm (ternaryCharacter ζ (weylProductPhase u u))]

theorem ternaryCharacter_norm {ζ : ℂ} (hζ : ζ^3 = 1) (t : Trit) :
    ‖ternaryCharacter ζ t‖ = 1 := by
  rw [ternaryCharacter, norm_pow, Complex.norm_eq_one_of_pow_eq_one hζ (by decide), one_pow]

theorem expectation_adjoint {n : ℕ} (ψ : StateVector n 3)
    (A : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation ψ A.conjTranspose = star (expectation ψ A) := by
  simp only [expectation, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem expectation_smul {n : ℕ} (ψ : StateVector n 3) (c : ℂ)
    (A : Matrix (Config n 3) (Config n 3) ℂ) :
    expectation ψ (c • A) = c * expectation ψ A := by
  simp only [expectation, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem weyl_expectation_norm_neg {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (ψ : StateVector n 3) (u : PauliLabel n) :
    ‖expectation ψ (weylMatrix ζ (-u))‖ = ‖expectation ψ (weylMatrix ζ u)‖ := by
  have h := congrArg norm (expectation_adjoint ψ (weylMatrix ζ u))
  simpa only [weyl_conjTranspose hζ, expectation_smul, norm_mul, ternaryCharacter_norm hζ,
    one_mul, norm_star] using h

theorem weyl_expectation_identity {n : ℕ} (ζ : ℂ) (ψ : StateVector n 3) :
    expectation ψ (weylMatrix ζ 0) = (∑ i : Config n 3, ‖ψ i‖^2 : ℝ) := by
  classical
  simp only [weyl_identity, expectation, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, Complex.ofReal_sum, Complex.ofReal_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj']

end AME113Results
