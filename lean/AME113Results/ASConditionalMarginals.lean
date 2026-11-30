import AME113Results.ASMixedSwap
import AME113Results.SchmidtErasure

/-! Conditional physical marginals obtained by contracting the flag of an AME state. -/

namespace AME113Results.AS

set_option backward.isDefEq.respectTransparency false

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

def flagEquiv : Fin 3 × Config 10 3 ≃ Config 11 3 where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by rcases p with ⟨a,x⟩; simp
  right_inv x := by simp

theorem flag_sum {R : Type*} [AddCommMonoid R] (f : Config 11 3 → R) :
    ∑ x, f x = ∑ a : Fin 3, ∑ y : Config 10 3, f (Fin.cons a y) := by
  rw [← Fintype.sum_prod_type', ← flagEquiv.sum_comp]
  rfl

def tailSites (S : Finset (Fin 10)) : Finset (Fin 11) := S.map (Fin.succEmb 10)

def flagSites (S : Finset (Fin 10)) : Finset (Fin 11) := insert 0 (tailSites S)

@[simp] theorem zero_not_mem_tailSites (S : Finset (Fin 10)) :
    (0 : Fin 11) ∉ tailSites S := by simp [tailSites]

@[simp] theorem succ_mem_tailSites (S : Finset (Fin 10)) (i : Fin 10) :
    i.succ ∈ tailSites S ↔ i ∈ S := by simp [tailSites]

@[simp] theorem zero_mem_flagSites (S : Finset (Fin 10)) :
    (0 : Fin 11) ∈ flagSites S := by simp [flagSites]

@[simp] theorem succ_mem_flagSites (S : Finset (Fin 10)) (i : Fin 10) :
    i.succ ∈ flagSites S ↔ i ∈ S := by simp [flagSites]

@[simp] theorem card_tailSites (S : Finset (Fin 10)) : (tailSites S).card = S.card := by
  simp [tailSites]

@[simp] theorem card_flagSites (S : Finset (Fin 10)) : (flagSites S).card = S.card+1 := by
  simp [flagSites]

theorem flag_agree_iff (S : Finset (Fin 10)) (a b : Fin 3) (x y : Config 10 3) :
    (∀ i ∈ flagSites S, (Fin.cons a x : Config 11 3) i = (Fin.cons b y : Config 11 3) i) ↔
      a = b ∧ ∀ i ∈ S, x i = y i := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (zero_mem_flagSites S), fun i hi => ?_⟩
    simpa using h i.succ ((succ_mem_flagSites S i).mpr hi)
  · rintro ⟨hab,hxy⟩ i hi
    refine Fin.cases ?_ (fun j => ?_) i hi
    · simpa using hab
    · intro hj
      simpa using hxy j ((succ_mem_flagSites S j).mp hj)

theorem flag_patch (S : Finset (Fin 10)) (a b : Fin 3) (x y : Config 10 3) :
    (fun i : Fin 11 => if i ∈ flagSites S then
      (Fin.cons b y : Config 11 3) i else (Fin.cons a x : Config 11 3) i) =
      (Fin.cons b (swapConfig S x y) : Config 11 3) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [swapConfig]

theorem tail_agree_iff (S : Finset (Fin 10)) (a b : Fin 3) (x y : Config 10 3) :
    (∀ i ∈ tailSites S, (Fin.cons a x : Config 11 3) i = (Fin.cons b y : Config 11 3) i) ↔
      ∀ i ∈ S, x i = y i := by
  constructor
  · intro h i hi
    simpa using h i.succ ((succ_mem_tailSites S i).mpr hi)
  · intro h i hi
    refine Fin.cases ?_ (fun j => ?_) i hi
    · simp
    · intro hj
      simpa using h j ((succ_mem_tailSites S j).mp hj)

theorem tail_patch (S : Finset (Fin 10)) (a b : Fin 3) (x y : Config 10 3) :
    (fun i : Fin 11 => if i ∈ tailSites S then
      (Fin.cons b y : Config 11 3) i else (Fin.cons a x : Config 11 3) i) =
      (Fin.cons a (swapConfig S x y) : Config 11 3) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [swapConfig]

/-- Matrix entries between two conditional flag branches. -/
def branchReduced (S : Finset (Fin 10)) (ψ : StateVector 11 3)
    (a b : Fin 3) : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ :=
  fun u v => ∑ z : ConfigOn Sᶜ 3,
    ψ (Fin.cons a (splice S u z)) * star (ψ (Fin.cons b (splice S v z)))

theorem tail_pinned_eq (S : Finset (Fin 10)) (ψ : StateVector 11 3)
    (x y : Config 10 3) :
    pinnedEntry (tailSites S) ψ (Fin.cons 0 x) (Fin.cons 0 y) =
      ∑ a : Fin 3, branchReduced S ψ a a (fun i => x i) (fun i => y i) := by
  classical
  unfold pinnedEntry
  rw [flag_sum]
  simp_rw [tail_agree_iff, tail_patch]
  apply sum_congr rfl
  intro a _
  rw [sum_split S, sum_comm]
  have hi (u : ConfigOn S 3) (z : ConfigOn Sᶜ 3) :
      (∀ i ∈ S, splice S u z i = x i) ↔ u = fun i : S => x i := by
    constructor
    · intro h
      funext i
      simpa using h i i.property
    · rintro rfl i hi
      simp [splice, hi]
  simp_rw [hi]
  simp only [sum_ite_eq', mem_univ, if_true]
  apply sum_congr rfl
  intro z _
  congr 2
  apply congrArg (fun z : Config 10 3 => ψ (Fin.cons a z))
  funext i
  by_cases hi : i ∈ S <;> simp [swapConfig, splice, hi]

/-- The sum of the three conditional branch marginals is the actual AME marginal. -/
theorem ame_sum_branchReduced {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 10)) (hS : S.card ≤ 5) :
    (∑ a : Fin 3, branchReduced S ψ a a) = (1/3 : ℂ)^S.card • 1 := by
  classical
  ext u v
  let z : ConfigOn Sᶜ 3 := fun _ => 0
  have h := ame_pinned hψ (tailSites S) (by simpa using hS)
    (Fin.cons 0 (splice S u z)) (Fin.cons 0 (splice S v z))
  rw [tail_pinned_eq] at h
  simp only [tail_agree_iff, card_tailSites] at h
  have hu : (fun i : S => splice S u z i) = u := by funext i; simp
  have hv : (fun i : S => splice S v z i) = v := by funext i; simp
  have he : (∀ i ∈ S, splice S u z i = splice S v z i) ↔ u=v := by
    constructor
    · intro hh
      funext i
      simpa using hh i i.property
    · rintro rfl
      simp
  simpa [hu,hv,he,Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply] using h

theorem flag_pinned_eq (S : Finset (Fin 10)) (ψ : StateVector 11 3)
    (a b : Fin 3) (x y : Config 10 3) :
    pinnedEntry (flagSites S) ψ (Fin.cons a x) (Fin.cons b y) =
      branchReduced S ψ a b (fun i => x i) (fun i => y i) := by
  classical
  unfold pinnedEntry
  rw [flag_sum, sum_comm]
  simp_rw [flag_agree_iff, flag_patch]
  have he (z : Config 10 3) :
      (∑ c : Fin 3, if c = a ∧ ∀ i ∈ S, z i = x i then
        ψ (Fin.cons c z) * star (ψ (Fin.cons b (swapConfig S z y))) else 0) =
      if ∀ i ∈ S, z i = x i then
        ψ (Fin.cons a z) * star (ψ (Fin.cons b (swapConfig S z y))) else 0 := by
    rw [sum_eq_single a]
    · simp only [true_and]
    · intro c _ hca
      exact if_neg (fun h => hca h.1)
    · simp
  simp_rw [he]
  rw [sum_split S, sum_comm]
  have hi (u : ConfigOn S 3) (z : ConfigOn Sᶜ 3) :
      (∀ i ∈ S, splice S u z i = x i) ↔ u = fun i : S => x i := by
    constructor
    · intro h
      funext i
      simpa using h i i.property
    · rintro rfl i hi
      simp [splice, hi]
  simp_rw [hi]
  simp only [sum_ite_eq', mem_univ, if_true]
  apply sum_congr rfl
  intro z _
  congr 2
  apply congrArg (fun z : Config 10 3 => ψ (Fin.cons b z))
  funext i
  by_cases hi : i ∈ S <;> simp [swapConfig, splice, hi]

/-- The AME flag-plus-subsystem marginal makes conditional slices orthogonal. -/
theorem ame_branchReduced {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 10)) (hS : S.card ≤ 4) (a b : Fin 3)
    (u v : ConfigOn S 3) :
    branchReduced S ψ a b u v =
      if a=b ∧ u=v then (1/3 : ℂ)^(S.card+1) else 0 := by
  classical
  let z : ConfigOn Sᶜ 3 := fun _ => 0
  have h := ame_pinned hψ (flagSites S) (by simp; omega)
    (Fin.cons a (splice S u z)) (Fin.cons b (splice S v z))
  rw [flag_pinned_eq] at h
  simp only [flag_agree_iff, card_flagSites] at h
  have hu : (fun i : S => splice S u z i) = u := by funext i; simp
  have hv : (fun i : S => splice S v z i) = v := by funext i; simp
  have he : (∀ i ∈ S, splice S u z i = splice S v z i) ↔ u=v := by
    constructor
    · intro hh
      funext i
      simpa using hh i i.property
    · rintro rfl
      simp
  simpa only [hu,hv,he] using h

/-- Unscaled postselection on the distinguished first qutrit. -/
def conditionalAmplitude (ψ : StateVector 11 3) (x : Fin 3 → ℂ) : Config 10 3 → ℂ :=
  fun z => ∑ a : Fin 3, x a * ψ (Fin.cons a z)

theorem reduced_conditionalAmplitude (S : Finset (Fin 10))
    (ψ : StateVector 11 3) (x : Fin 3 → ℂ) (u v : ConfigOn S 3) :
    reduced S (conditionalAmplitude ψ x) u v =
      ∑ a : Fin 3, ∑ b : Fin 3, x a * star (x b) * branchReduced S ψ a b u v := by
  classical
  unfold reduced conditionalAmplitude branchReduced
  simp only [star_sum, star_mul, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro z _
  ring

/-- Actual conditional states retain four-site maximal mixing. -/
theorem ame_conditional_reduced {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3)
    (S : Finset (Fin 10)) (hS : S.card ≤ 4) :
    reduced S (conditionalAmplitude ψ x) = (1/3 : ℂ)^S.card • 1 := by
  classical
  ext u v
  rw [reduced_conditionalAmplitude]
  simp_rw [ame_branchReduced hψ S hS]
  have hx' : ∑ a, x a * star (x a) = (3 : ℂ) := by
    simp_rw [AME113.mul_star_self_eq]
    rw [← Complex.ofReal_sum, hx]
    norm_num
  by_cases huv : u=v
  · subst v
    simp only [and_true, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    rw [← sum_mul, hx', Matrix.smul_apply, Matrix.one_apply, if_pos rfl,
      smul_eq_mul, mul_one, pow_succ]
    ring
  · simp [huv, Matrix.smul_apply]

theorem conditional_norm_sq {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) :
    (∑ z : Config 10 3, ‖conditionalAmplitude ψ x z‖^2) =
      (1/3 : ℝ) * ∑ a, ‖x a‖^2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  simp_rw [← AME113.mul_star_self_eq]
  rw [← reduced_trace (∅ : Finset (Fin 10))]
  unfold Matrix.trace
  change (∑ u : ConfigOn (∅ : Finset (Fin 10)) 3,
    reduced ∅ (conditionalAmplitude ψ x) u u) = _
  simp_rw [reduced_conditionalAmplitude, ame_branchReduced hψ ∅ (by simp)]
  simp only [card_empty, zero_add, pow_one, and_true, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, if_true]
  rw [sum_comm]
  simp only [sum_const, card_univ, card_configOn, card_empty, pow_zero, one_smul]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem conditional_normalized {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3) :
    ∑ z : Config 10 3, ‖conditionalAmplitude ψ x z‖^2 = 1 := by
  rw [conditional_norm_sq hψ, hx]
  norm_num

theorem conditional_coefficients_of_normalized {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ z : Config 10 3, ‖conditionalAmplitude ψ x z‖^2 = 1) :
    ∑ a, ‖x a‖^2 = 3 := by
  rw [conditional_norm_sq hψ] at hx
  linarith

theorem ame_conditional_purity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (hx : ∑ a, ‖x a‖^2 = 3)
    (S : Finset (Fin 10)) (hS : S.card ≤ 4) :
    purity S (conditionalAmplitude ψ x) = (1/3 : ℝ)^S.card := by
  classical
  unfold purity
  rw [ame_conditional_reduced hψ x hx S hS]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_one, mul_zero, apply_ite, norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)]
  simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul,
    card_configOn, Nat.cast_pow, Nat.cast_ofNat]
  norm_num only [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
  calc
    (3 : ℝ)^S.card * ((1/3 : ℝ)^S.card)^2 =
        ((3 : ℝ)^S.card * (1/3 : ℝ)^S.card) * (1/3 : ℝ)^S.card := by ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- Cross marginals of a conditional vector and an individual flag branch. -/
theorem conditional_crossReduced {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (x : Fin 3 → ℂ) (a : Fin 3) (S : Finset (Fin 10)) (hS : S.card ≤ 4)
    (u v : ConfigOn S 3) :
    crossReduced S (conditionalAmplitude ψ x) (fun z => ψ (Fin.cons a z)) u v =
      if u=v then x a * (1/3 : ℂ)^(S.card+1) else 0 := by
  classical
  unfold crossReduced conditionalAmplitude
  simp only [sum_mul]
  rw [sum_comm]
  have he (b : Fin 3) :
      (∑ z : ConfigOn Sᶜ 3,
        x b * ψ (Fin.cons b (splice S u z)) * star (ψ (Fin.cons a (splice S v z)))) =
      x b * branchReduced S ψ b a u v := by
    simp only [branchReduced, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he, ame_branchReduced hψ S hS]
  by_cases huv : u=v <;> simp [huv]

end
end AME113Results.AS
