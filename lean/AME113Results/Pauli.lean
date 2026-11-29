import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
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

/-- The bilinear symplectic form on physical Pauli labels. -/
def pauliForm (n : ℕ) : LinearMap.BilinForm Trit (PauliLabel n) :=
  LinearMap.mk₂ Trit commutation commutation_add_left commutation_smul_left
    commutation_add_right commutation_smul_right

theorem pauliForm_apply {n : ℕ} (u v : PauliLabel n) :
    pauliForm n u v = commutation u v := rfl

theorem pauliForm_isAlt (n : ℕ) : (pauliForm n).IsAlt :=
  commutation_self

theorem pauliForm_isRefl (n : ℕ) : (pauliForm n).IsRefl := by
  intro u v h
  change commutation v u = 0
  rw [commutation_swap v u, ← pauliForm_apply, h, neg_zero]

theorem pauliForm_nondegenerate (n : ℕ) : (pauliForm n).Nondegenerate := by
  classical
  have hz (u : PauliLabel n) (h : ∀ v, pauliForm n u v = 0) : u = 0 := by
    funext i
    have ha := h (Pi.single i ((0 : Trit), (1 : Trit)))
    have hb := h (Pi.single i ((1 : Trit), (0 : Trit)))
    rw [pauliForm_apply, commutation, Finset.sum_eq_single i] at ha hb
    · apply Prod.ext
      · simpa using ha
      · simpa using hb
    all_goals simp_all
  exact ⟨hz, fun u h => hz u fun v => pauliForm_isRefl n v u (h v)⟩

theorem finrank_pauliLabel (n : ℕ) : Module.finrank Trit (PauliLabel n) = 2*n := by
  simp [Module.finrank_pi_fintype, Module.finrank_prod, Nat.mul_comm]

/-- The physical labels that commute with every element of a submodule. -/
def pauliCentralizer {n : ℕ} (L : Submodule Trit (PauliLabel n)) :
    Submodule Trit (PauliLabel n) := (pauliForm n).orthogonal L

theorem mem_pauliCentralizer {n : ℕ} {L : Submodule Trit (PauliLabel n)} {u : PauliLabel n} :
    u ∈ pauliCentralizer L ↔ ∀ v ∈ L, commutation u v = 0 := by
  change (∀ v ∈ L, commutation v u = 0) ↔ _
  simp only [commutation_swap _ u, neg_eq_zero]

theorem finrank_pauliCentralizer {n : ℕ} (L : Submodule Trit (PauliLabel n)) :
    Module.finrank Trit (pauliCentralizer L) = 2*n - Module.finrank Trit L := by
  rw [pauliCentralizer, (pauliForm n).finrank_orthogonal (pauliForm_nondegenerate n),
    finrank_pauliLabel]

theorem pauliCentralizer_twice {n : ℕ} (L : Submodule Trit (PauliLabel n)) :
    pauliCentralizer (pauliCentralizer L) = L :=
  (pauliForm n).orthogonal_orthogonal (pauliForm_nondegenerate n) (pauliForm_isRefl n) L

theorem le_pauliCentralizer {n : ℕ} {L : Submodule Trit (PauliLabel n)}
    (hL : IsIsotropic L) : L ≤ pauliCentralizer L :=
  fun u hu => mem_pauliCentralizer.mpr (hL u hu)

theorem pauliCentralizer_eq_of_maximal {n : ℕ} {L : Submodule Trit (PauliLabel n)}
    (hL : IsIsotropic L) (hd : Module.finrank Trit L = n) : pauliCentralizer L = L := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (le_pauliCentralizer hL)
  rw [finrank_pauliCentralizer, hd]
  omega

/-- A centralizing direction outside an isotropic code increases the rank by one. -/
theorem isotropic_extend {n : ℕ} {L : Submodule Trit (PauliLabel n)}
    (hL : IsIsotropic L) {u : PauliLabel n} (hc : u ∈ pauliCentralizer L) (hu : u ∉ L) :
    IsIsotropic (L ⊔ Trit ∙ u) ∧
      Module.finrank Trit (L ⊔ Trit ∙ u : Submodule Trit (PauliLabel n)) =
        Module.finrank Trit L + 1 := by
  have hcu := mem_pauliCentralizer.mp hc
  have h0 : u ≠ 0 := fun h => hu (h ▸ L.zero_mem)
  have hdis : Disjoint L (Trit ∙ u) := by
    rw [Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv'
    by_contra hn
    have ha : a ≠ 0 := by intro h; simp [h] at hn
    exact hu (by
      have hm := L.smul_mem a⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at hm)
  refine ⟨?_, ?_⟩
  · intro v hv w hw
    obtain ⟨v', hv', a, ha, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨w', hw', b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [commutation_add_left, commutation_add_right, commutation_add_right,
      commutation_smul_left, commutation_smul_left, commutation_smul_right,
      commutation_smul_right, hL v' hv' w' hw', hcu w' hw', commutation_self,
      commutation_swap v' u, hcu v' hv']
    simp
  · have h := Submodule.finrank_sup_add_finrank_inf_eq L (Trit ∙ u)
    rw [disjoint_iff] at hdis
    rwa [hdis, finrank_bot, add_zero, finrank_span_singleton h0] at h

theorem low_weight_of_rank_ten_extension (hD : DanielsenDistanceBound)
    {L : Submodule Trit (PauliLabel 11)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = 10)
    (hn : ∀ w ∈ L, w ≠ 0 → 5 < pauliWeight w)
    {u : PauliLabel 11} (hc : u ∈ pauliCentralizer L) (hu : u ∉ L) :
    ∃ v ∈ L, ∃ a : Trit, a ≠ 0 ∧ v + a • u ≠ 0 ∧ pauliWeight (v + a • u) ≤ 5 := by
  obtain ⟨hi, hr⟩ := isotropic_extend hL hc hu
  rw [hd] at hr
  obtain ⟨w, hw, hw0, hwt⟩ := hD _ hr hi
  obtain ⟨v, hv, q, hq, rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hq
  refine ⟨v, hv, a, ?_, hw0, hwt⟩
  rintro rfl
  simp only [zero_smul, add_zero] at hw0 hwt
  exact (not_lt_of_ge hwt) (hn v hv hw0)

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
