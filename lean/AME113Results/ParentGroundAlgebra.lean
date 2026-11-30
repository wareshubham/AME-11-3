import AME113Results.ParentHamiltonianPhysical
import AME113Results.SixSiteConnectivity

/-! Local matrix representatives of the physical parent ground space. -/

namespace AME113Results.ParentGroundAlgebra

open OpenQuantumProblem35 Finset ParentHamiltonianPhysical
open scoped BigOperators Matrix ComplexOrder

noncomputable section

def fiveHead (π : Equiv.Perm (Fin 11)) (x : Config 11 3) : Config 5 3 :=
  ((AME113.splitEquiv π).symm x).1

def sixTail (π : Equiv.Perm (Fin 11)) (x : Config 11 3) : Config 6 3 :=
  ((AME113.splitEquiv π).symm x).2

def replaceFive (π : Equiv.Perm (Fin 11)) (a : Config 5 3) (x : Config 11 3) :
    Config 11 3 := AME113.splitEquiv π (a, sixTail π x)

theorem replaceFive_inside (π : Equiv.Perm (Fin 11)) (a : Config 5 3)
    (x : Config 11 3) (i : Fin 11) (hi : (π i).val < 5) :
    replaceFive π a x i = a ⟨(π i).val, hi⟩ := by
  simp [replaceFive, AME113.splitEquiv_apply, permuteConfig, combineFirst, hi]

theorem replaceFive_outside (π : Equiv.Perm (Fin 11)) (a : Config 5 3)
    (x : Config 11 3) (i : Fin 11) (hi : ¬(π i).val < 5) :
    replaceFive π a x i = x i := by
  have hidx : rightIndex (by norm_num : 5 ≤ 11)
      ⟨(π i).val - 5, by omega⟩ = π i := by
    ext
    simp [rightIndex]
    omega
  simp [replaceFive, permuteConfig, combineFirst, hi,
    sixTail, AME113.splitEquiv, hidx]

@[simp] theorem fiveHead_replaceFive (π : Equiv.Perm (Fin 11)) (a : Config 5 3)
    (x : Config 11 3) : fiveHead π (replaceFive π a x) = a := by
  simp [fiveHead, replaceFive]

@[simp] theorem sixTail_replaceFive (π : Equiv.Perm (Fin 11)) (a : Config 5 3)
    (x : Config 11 3) : sixTail π (replaceFive π a x) = sixTail π x := by
  simp [sixTail, replaceFive]

@[simp] theorem replaceFive_replaceFive (π : Equiv.Perm (Fin 11)) (a b : Config 5 3)
    (x : Config 11 3) : replaceFive π a (replaceFive π b x) = replaceFive π a x := by
  simp [replaceFive, sixTail]

/-- Matrix action on the five selected sites of an arbitrary full vector. -/
def fiveApply (π : Equiv.Perm (Fin 11)) (A : Matrix (Config 5 3) (Config 5 3) ℂ)
    (v : Config 11 3 → ℂ) : Config 11 3 → ℂ :=
  fun x => ∑ a, A (fiveHead π x) a * v (replaceFive π a x)

theorem fiveApply_source (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (A : Matrix (Config 5 3) (Config 5 3) ℂ) :
    fiveApply π A (fun x => ψ x) = fiveAction ψ π A := rfl

@[simp] theorem fiveApply_split (π : Equiv.Perm (Fin 11))
    (A : Matrix (Config 5 3) (Config 5 3) ℂ) (v : Config 11 3 → ℂ)
    (a : Config 5 3) (b : Config 6 3) :
    fiveApply π A v (AME113.splitEquiv π (a, b)) =
      ∑ c, A a c * v (AME113.splitEquiv π (c, b)) := by
  simp [fiveApply, fiveHead, replaceFive, sixTail]

theorem fiveApply_mul (π : Equiv.Perm (Fin 11))
    (A B : Matrix (Config 5 3) (Config 5 3) ℂ) (v : Config 11 3 → ℂ) :
    fiveApply π (A * B) v = fiveApply π A (fiveApply π B v) := by
  funext x
  simp only [fiveApply, Matrix.mul_apply, sum_mul, mul_sum,
    fiveHead_replaceFive, replaceFive_replaceFive]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem fiveHead_replaceFive_disjoint (π τ : Equiv.Perm (Fin 11))
    (h : ∀ i, (π i).val < 5 → ¬(τ i).val < 5)
    (b : Config 5 3) (x : Config 11 3) :
    fiveHead π (replaceFive τ b x) = fiveHead π x := by
  funext i
  change replaceFive τ b x (π.symm (leftIndex (by norm_num : 5 ≤ 11) i)) = _
  apply replaceFive_outside
  apply h
  simp [leftIndex]

theorem replaceFive_commute (π τ : Equiv.Perm (Fin 11))
    (h : ∀ i, (π i).val < 5 → ¬(τ i).val < 5)
    (a b : Config 5 3) (x : Config 11 3) :
    replaceFive π a (replaceFive τ b x) = replaceFive τ b (replaceFive π a x) := by
  funext i
  by_cases hp : (π i).val < 5
  · have ht := h i hp
    rw [replaceFive_inside _ _ _ _ hp, replaceFive_outside _ _ _ _ ht,
      replaceFive_inside _ _ _ _ hp]
  · by_cases ht : (τ i).val < 5
    · rw [replaceFive_outside _ _ _ _ hp, replaceFive_inside _ _ _ _ ht,
        replaceFive_inside _ _ _ _ ht]
    · simp only [replaceFive_outside _ _ _ _ hp, replaceFive_outside _ _ _ _ ht]

/-- Operators on disjoint physical five-site subsystems commute. -/
theorem fiveApply_commute (π τ : Equiv.Perm (Fin 11))
    (h : ∀ i, (π i).val < 5 → ¬(τ i).val < 5)
    (A B : Matrix (Config 5 3) (Config 5 3) ℂ) (v : Config 11 3 → ℂ) :
    fiveApply π A (fiveApply τ B v) = fiveApply τ B (fiveApply π A v) := by
  have h' : ∀ i, (τ i).val < 5 → ¬(π i).val < 5 :=
    fun i ht hp => h i hp ht
  funext x
  simp only [fiveApply, fiveHead_replaceFive_disjoint π τ h,
    fiveHead_replaceFive_disjoint τ π h', mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [replaceFive_commute π τ h]
  ring

theorem neighbor_disjoint (D : SixSet) (i : Fin 11) (hi : i ∈ D.val) :
    ∀ j, (cutPermutation D j).val < 5 →
      ¬(cutPermutation (SixSiteCuts.neighbor D i hi) j).val < 5 := by
  intro j hj
  rw [cutPermutation_spec] at hj ⊢
  simp [SixSiteCuts.neighbor, hj]

/-- The product candidate formed using one physical cut. -/
def cutProduct {ψ : StateVector 11 3} (D : SixSet) (u v : groundSpace ψ) :
    Config 11 3 → ℂ :=
  fiveAction ψ (cutPermutation D)
    (fiveRepresentative ψ (cutPermutation D) u.val *
      fiveRepresentative ψ (cutPermutation D) v.val)

theorem cutProduct_eq_apply {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (u v : groundSpace ψ) :
    cutProduct D u v =
      fiveApply (cutPermutation D) (fiveRepresentative ψ (cutPermutation D) u.val) v.val := by
  rw [cutProduct, ← fiveApply_source, fiveApply_mul, fiveApply_source,
    ground_fiveRepresentative hψ]

/-- Passing across a disjoint five-site pair reverses the order of the product. -/
theorem cutProduct_neighbor {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (i : Fin 11) (hi : i ∈ D.val) (u v : groundSpace ψ) :
    cutProduct D u v = cutProduct (SixSiteCuts.neighbor D i hi) v u := by
  let E := SixSiteCuts.neighbor D i hi
  rw [cutProduct_eq_apply hψ, cutProduct_eq_apply hψ]
  conv_lhs => rw [← ground_fiveRepresentative hψ v E, ← fiveApply_source]
  rw [fiveApply_commute _ _ (neighbor_disjoint D i hi), fiveApply_source,
    ground_fiveRepresentative hψ]

theorem cutProduct_adj {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {D E : SixSet} (hDE : SixSiteCuts.Adj D E) (u v : groundSpace ψ) :
    cutProduct D u v = cutProduct E v u := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hDE
  obtain ⟨hiD, rfl⟩ := SixSiteCuts.eq_neighbor_of_intersection hi
  exact cutProduct_neighbor hψ D i hiD u v

theorem cutProduct_independent {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (u v : groundSpace ψ) : cutProduct D u v = cutProduct E u v := by
  let f := fun C : SixSet => (cutProduct C u v, cutProduct C v u)
  have hf : ∀ B C, SixSiteCuts.Adj B C → f C = Prod.swap (f B) := by
    intro B C hBC
    exact Prod.ext (cutProduct_adj hψ hBC v u).symm (cutProduct_adj hψ hBC u v).symm
  exact congrArg Prod.fst
    (SixSiteCuts.constant_of_adj_involution f Prod.swap (fun _ => rfl) hf D E)

/-- Commutativity is derived from the physical disjoint-cut graph. -/
theorem cutProduct_comm {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (u v : groundSpace ψ) : cutProduct D u v = cutProduct D v u := by
  let f := fun C : SixSet => (cutProduct C u v, cutProduct C v u)
  have hf : ∀ B C, SixSiteCuts.Adj B C → f C = Prod.swap (f B) := by
    intro B C hBC
    exact Prod.ext (cutProduct_adj hψ hBC v u).symm (cutProduct_adj hψ hBC u v).symm
  exact (congrArg Prod.fst
    (SixSiteCuts.fixed_of_adj_involution f Prod.swap (fun _ => rfl) hf D)).symm

theorem parentProjector_fiveAction {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (A : Matrix (Config 5 3) (Config 5 3) ℂ) :
    parentProjector ψ D *ᵥ fiveAction ψ (cutPermutation D) A =
      fiveAction ψ (cutPermutation D) A := by
  rw [parentProjector, ← fiveAction_fiveRepresentative, fiveRepresentative_fiveAction hψ]

/-- Products of physical ground vectors remain in the physical Hamiltonian kernel. -/
theorem cutProduct_mem_groundSpace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (u v : groundSpace ψ) : cutProduct D u v ∈ groundSpace ψ := by
  rw [mem_groundSpace_iff hψ]
  intro E
  rw [cutProduct_independent hψ D E u v]
  exact parentProjector_fiveAction hψ E _

theorem fiveRepresentative_cutProduct {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (u v : groundSpace ψ) :
    fiveRepresentative ψ (cutPermutation E) (cutProduct D u v) =
      fiveRepresentative ψ (cutPermutation E) u.val *
        fiveRepresentative ψ (cutPermutation E) v.val := by
  rw [cutProduct_independent hψ D E u v, cutProduct, fiveRepresentative_fiveAction hψ]

/-- Every five-site representation of the physical ground algebra is commutative. -/
theorem ground_representatives_commute {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (u v : groundSpace ψ) :
    Commute (fiveRepresentative ψ (cutPermutation D) u.val)
      (fiveRepresentative ψ (cutPermutation D) v.val) := by
  change _ * _ = _ * _
  apply fiveAction_injective hψ (cutPermutation D)
  exact cutProduct_comm hψ D u v

/-- Adjointness of the actual local matrix action on arbitrary full vectors. -/
theorem fiveApply_adjoint (π : Equiv.Perm (Fin 11))
    (A : Matrix (Config 5 3) (Config 5 3) ℂ) (u v : Config 11 3 → ℂ) :
    star (fiveApply π A u) ⬝ᵥ v = star u ⬝ᵥ fiveApply π Aᴴ v := by
  unfold dotProduct
  rw [AME113.sum_split π, AME113.sum_split π]
  simp only [Pi.star_apply, fiveApply_split, star_sum, star_mul, sum_mul,
    mul_sum, Matrix.conjTranspose_apply]
  calc
    _ = ∑ b : Config 6 3, ∑ a : Config 5 3, ∑ c : Config 5 3,
        star (u (AME113.splitEquiv π (c, b))) * star (A a c) *
          v (AME113.splitEquiv π (a, b)) := sum_comm
    _ = ∑ b : Config 6 3, ∑ c : Config 5 3, ∑ a : Config 5 3,
        star (u (AME113.splitEquiv π (c, b))) * star (A a c) *
          v (AME113.splitEquiv π (a, b)) := by
      apply sum_congr rfl
      intro b _
      exact sum_comm
    _ = ∑ c : Config 5 3, ∑ b : Config 6 3, ∑ a : Config 5 3,
        star (u (AME113.splitEquiv π (c, b))) * star (A a c) *
          v (AME113.splitEquiv π (a, b)) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      ring

/-- The AME source gives the normalized trace on every five-site matrix algebra. -/
theorem fiveApply_source_expectation {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (A : Matrix (Config 5 3) (Config 5 3) ℂ) :
    star (fun x => ψ x) ⬝ᵥ fiveApply π A (fun x => ψ x) =
      (243 : ℂ)⁻¹ * Matrix.trace A := by
  unfold dotProduct
  rw [AME113.sum_split π]
  simp only [Pi.star_apply, fiveApply_split, mul_sum]
  calc
    _ = ∑ a : Config 5 3, ∑ c : Config 5 3,
        A a c * ∑ b : Config 6 3,
          ψ (AME113.splitEquiv π (c, b)) * star (ψ (AME113.splitEquiv π (a, b))) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp only [mul_sum]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by
      simp_rw [AME113.ame_entry hψ π]
      simp [Matrix.trace, mul_sum, mul_comm]

/-- Exact normalized Hilbert--Schmidt inner products of local representatives. -/
theorem fiveAction_inner {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (A B : Matrix (Config 5 3) (Config 5 3) ℂ) :
    star (fiveAction ψ π A) ⬝ᵥ fiveAction ψ π B =
      (243 : ℂ)⁻¹ * Matrix.trace (Aᴴ * B) := by
  rw [← fiveApply_source, ← fiveApply_source, fiveApply_adjoint, ← fiveApply_mul,
    fiveApply_source_expectation hψ]

theorem fiveAction_adjoint_norm {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (A : Matrix (Config 5 3) (Config 5 3) ℂ) :
    star (fiveAction ψ π Aᴴ) ⬝ᵥ fiveAction ψ π Aᴴ =
      star (fiveAction ψ π A) ⬝ᵥ fiveAction ψ π A := by
  rw [fiveAction_inner hψ, fiveAction_inner hψ, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]

/-- The adjoint candidate associated with one physical cut. -/
def cutAdjoint {ψ : StateVector 11 3} (D : SixSet) (u : groundSpace ψ) :
    Config 11 3 → ℂ :=
  fiveAction ψ (cutPermutation D) (fiveRepresentative ψ (cutPermutation D) u.val)ᴴ

theorem cutAdjoint_norm {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (u : groundSpace ψ) :
    star (cutAdjoint D u) ⬝ᵥ cutAdjoint D u = star u.val ⬝ᵥ u.val := by
  rw [cutAdjoint, fiveAction_adjoint_norm hψ, ground_fiveRepresentative hψ]

theorem cutAdjoint_neighbor_cross {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (i : Fin 11) (hi : i ∈ D.val) (u : groundSpace ψ) :
    star (cutAdjoint D u) ⬝ᵥ cutAdjoint (SixSiteCuts.neighbor D i hi) u =
      star u.val ⬝ᵥ u.val := by
  unfold cutAdjoint
  rw [← fiveApply_source, ← fiveApply_source, fiveApply_adjoint,
    Matrix.conjTranspose_conjTranspose]
  rw [fiveApply_commute _ _ (neighbor_disjoint D i hi), ← fiveApply_adjoint]
  rw [fiveApply_source, fiveApply_source, ground_fiveRepresentative hψ,
    ground_fiveRepresentative hψ]

theorem cutAdjoint_neighbor {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (i : Fin 11) (hi : i ∈ D.val) (u : groundSpace ψ) :
    cutAdjoint D u = cutAdjoint (SixSiteCuts.neighbor D i hi) u := by
  let E := SixSiteCuts.neighbor D i hi
  have hDE := cutAdjoint_neighbor_cross hψ D i hi u
  have hED := cutAdjoint_neighbor_cross hψ E i (SixSiteCuts.mem_neighbor D i hi) u
  rw [show SixSiteCuts.neighbor E i (SixSiteCuts.mem_neighbor D i hi) = D from
    SixSiteCuts.neighbor_neighbor D i hi] at hED
  have hz : star (cutAdjoint D u - cutAdjoint E u) ⬝ᵥ
      (cutAdjoint D u - cutAdjoint E u) = 0 := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      cutAdjoint_norm hψ, cutAdjoint_norm hψ, hDE, hED]
    ring
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hz)

theorem cutAdjoint_adj {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {D E : SixSet} (hDE : SixSiteCuts.Adj D E) (u : groundSpace ψ) :
    cutAdjoint D u = cutAdjoint E u := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hDE
  obtain ⟨hiD, rfl⟩ := SixSiteCuts.eq_neighbor_of_intersection hi
  exact cutAdjoint_neighbor hψ D i hiD u

theorem cutAdjoint_independent {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (u : groundSpace ψ) : cutAdjoint D u = cutAdjoint E u :=
  SixSiteCuts.constant_of_adj_involution (fun C => cutAdjoint C u) id (fun _ => rfl)
    (fun _ _ h => (cutAdjoint_adj hψ h u).symm) D E

/-- Adjoint closure of the physical ground algebra. -/
theorem cutAdjoint_mem_groundSpace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D : SixSet) (u : groundSpace ψ) : cutAdjoint D u ∈ groundSpace ψ := by
  rw [mem_groundSpace_iff hψ]
  intro E
  rw [cutAdjoint_independent hψ D E u]
  exact parentProjector_fiveAction hψ E _

theorem fiveRepresentative_cutAdjoint {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (D E : SixSet) (u : groundSpace ψ) :
    fiveRepresentative ψ (cutPermutation E) (cutAdjoint D u) =
      (fiveRepresentative ψ (cutPermutation E) u.val)ᴴ := by
  rw [cutAdjoint_independent hψ D E u, cutAdjoint, fiveRepresentative_fiveAction hψ]

end

end AME113Results.ParentGroundAlgebra
