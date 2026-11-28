import AME113.Marginals
import AME113Results.Pauli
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

end AME113Results
