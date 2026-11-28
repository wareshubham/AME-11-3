import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! The ternary symplectic label model and the one-site extension of a commuting code. -/

namespace AME113Results

open scoped BigOperators

abbrev Trit := ZMod 3
abbrev PauliLabel (n : ℕ) := Fin n → Trit × Trit

/-- Physical qutrit weight, counting the nonidentity sites of a Pauli label. -/
def pauliWeight {n : ℕ} (x : PauliLabel n) : ℕ :=
  ∑ i, if x i = 0 then 0 else 1

/-- The symplectic commutation pairing over the ternary field. -/
def commutation {n : ℕ} (x y : PauliLabel n) : Trit :=
  ∑ i, ((x i).1 * (y i).2 - (x i).2 * (y i).1)

def IsIsotropic {n : ℕ} (L : Submodule Trit (PauliLabel n)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, commutation x y = 0

/-- The exact consequence of Danielsen's classification used in the proofs. -/
def DanielsenDistanceBound : Prop :=
  ∀ L : Submodule Trit (PauliLabel 11), Module.finrank Trit L = 11 → IsIsotropic L →
    ∃ x ∈ L, x ≠ 0 ∧ pauliWeight x ≤ 5

private theorem commutation_add_left {n : ℕ} (x y z : PauliLabel n) :
    commutation (x+y) z = commutation x z + commutation y z := by
  unfold commutation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

private theorem commutation_add_right {n : ℕ} (x y z : PauliLabel n) :
    commutation x (y+z) = commutation x y + commutation x z := by
  unfold commutation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

private theorem commutation_smul_left {n : ℕ} (a : Trit) (x y : PauliLabel n) :
    commutation (a • x) y = a * commutation x y := by
  unfold commutation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a * (x i).1 * (y i).2 - a * (x i).2 * (y i).1 =
    a * ((x i).1 * (y i).2 - (x i).2 * (y i).1)
  ring

private theorem commutation_smul_right {n : ℕ} (a : Trit) (x y : PauliLabel n) :
    commutation x (a • y) = a * commutation x y := by
  unfold commutation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (x i).1 * (a * (y i).2) - (x i).2 * (a * (y i).1) =
    a * ((x i).1 * (y i).2 - (x i).2 * (y i).1)
  ring

private theorem commutation_swap {n : ℕ} (x y : PauliLabel n) :
    commutation x y = -commutation y x := by
  unfold commutation
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem commutation_self {n : ℕ} (x : PauliLabel n) : commutation x x = 0 := by
  unfold commutation
  apply Finset.sum_eq_zero
  intro i _
  ring

private def flag {n : ℕ} (x z : Trit) (tail : PauliLabel n) : PauliLabel (n+1) :=
  Fin.cons (x,z) tail

private theorem weight_flag {n : ℕ} (x z : Trit) (tail : PauliLabel n) :
    pauliWeight (flag x z tail) = (if (x,z) = 0 then 0 else 1) + pauliWeight tail := by
  simp [pauliWeight, flag, Fin.sum_univ_succ]

private theorem weight_smul {n : ℕ} {a : Trit} (ha : a ≠ 0) (x : PauliLabel n) :
    pauliWeight (a • x) = pauliWeight x := by
  simp [pauliWeight, Pi.smul_apply, ha]

private theorem commutation_flag {n : ℕ} (x z x' z' : Trit) (u v : PauliLabel n) :
    commutation (flag x z u) (flag x' z' v) = x*z' - z*x' + commutation u v := by
  simp [commutation, flag, Fin.sum_univ_succ]
  ring

private def extendCode (L : Submodule Trit (PauliLabel 10)) (T : PauliLabel 10) :
    Trit × L →ₗ[Trit] PauliLabel 11 where
  toFun p := flag p.1 (-commutation T p.2.val) (p.1 • T + p.2.val)
  map_add' p q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [flag, commutation_add_right, add_comm]
    · simp [flag, add_smul, add_assoc, add_left_comm, add_comm]
  map_smul' a p := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [flag, commutation_smul_right, smul_eq_mul, mul_neg]
    · simp [flag, smul_add, mul_smul]

private theorem extension_injective (L : Submodule Trit (PauliLabel 10)) (T : PauliLabel 10) :
    Function.Injective (extendCode L T) := by
  intro p q hpq
  change flag p.1 (-commutation T p.2.val) (p.1 • T + p.2.val) =
    flag q.1 (-commutation T q.2.val) (q.1 • T + q.2.val) at hpq
  have hhead : p.1 = q.1 := by
    simpa [flag] using congrArg (fun w : PauliLabel 11 => (w 0).1) hpq
  apply Prod.ext hhead
  apply Subtype.ext
  funext i
  have htail := congrFun hpq i.succ
  simp only [flag, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, hhead] at htail
  exact add_left_cancel htail

private theorem extension_isotropic {L : Submodule Trit (PauliLabel 10)}
    (hL : IsIsotropic L) (T : PauliLabel 10) : IsIsotropic (extendCode L T).range := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  change commutation (flag p.1 (-commutation T p.2.val) (p.1 • T + p.2.val))
    (flag q.1 (-commutation T q.2.val) (q.1 • T + q.2.val)) = 0
  rw [commutation_flag, commutation_add_left, commutation_add_right, commutation_add_right]
  simp only [commutation_smul_left, commutation_smul_right, commutation_self,
    hL _ p.2.property _ q.2.property]
  rw [commutation_swap p.2.val T]
  ring

/-- A syndrome missing at weight four must vanish on a weight-five member of the commuting space. -/
theorem missing_syndrome_has_weight_five_annihilator
    (hD : DanielsenDistanceBound)
    (L : Submodule Trit (PauliLabel 10)) (hdim : Module.finrank Trit L = 10)
    (hL : IsIsotropic L) (h5 : ∀ u ∈ L, u ≠ 0 → 5 ≤ pauliWeight u)
    (T : PauliLabel 10)
    (hmissing : ∀ W : PauliLabel 10, (∀ p ∈ L, commutation W p = commutation T p) →
      5 ≤ pauliWeight W) :
    ∃ p ∈ L, pauliWeight p = 5 ∧ commutation T p = 0 := by
  let F := extendCode L T
  have he := LinearEquiv.ofInjective F (extension_injective L T)
  have hdimExt : Module.finrank Trit F.range = 11 := by
    rw [← he.finrank_eq, Module.finrank_prod, Module.finrank_self, hdim]
  obtain ⟨_, ⟨⟨a, v⟩, rfl⟩, hne, hw⟩ := hD F.range hdimExt (extension_isotropic hL T)
  change flag a (-commutation T v.val) (a • T + v.val) ≠ 0 at hne
  change pauliWeight (flag a (-commutation T v.val) (a • T + v.val)) ≤ 5 at hw
  by_cases ha : a = 0
  · subst a
    have hv : v.val ≠ 0 := by
      intro hz
      apply hne
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [flag, hz, commutation]
      · simp [flag, hz]
    have hv5 := h5 v.val v.property hv
    rw [zero_smul, zero_add, weight_flag] at hw
    have hb : commutation T v.val = 0 := by
      by_contra hb
      have hb' : ((0 : Trit), -commutation T v.val) ≠ 0 := by
        simp [hb]
      simp only [if_neg hb'] at hw
      omega
    exact ⟨v.val, v.property, by simp [hb] at hw; omega, hb⟩
  · have hsame (p : PauliLabel 10) (hp : p ∈ L) :
        commutation (a⁻¹ • (a • T + v.val)) p = commutation T p := by
      rw [commutation_smul_left, commutation_add_left, commutation_smul_left,
        hL _ v.property _ hp, add_zero, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    have ht := hmissing _ hsame
    rw [weight_smul (inv_ne_zero ha)] at ht
    have hhead : (a, -commutation T v.val) ≠ 0 := by simp [ha]
    rw [weight_flag, if_neg hhead] at hw
    omega

end AME113Results
