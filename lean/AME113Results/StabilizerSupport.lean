import AME113Results.PhaseMasks
import Mathlib.FieldTheory.Finiteness

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

private abbrev TritWord (n : ℕ) := Fin n → Trit

def translationPart (n : ℕ) : PauliLabel n →ₗ[Trit] (Fin n → Trit) where
  toFun u i := (u i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def phaseLabel (n : ℕ) : TritWord n →ₗ[Trit] PauliLabel n where
  toFun z i := (0, z i)
  map_add' x y := by ext i <;> simp
  map_smul' a x := by ext i <;> simp

private def translationLabel (n : ℕ) : TritWord n →ₗ[Trit] PauliLabel n where
  toFun z i := (z i, 0)
  map_add' x y := by ext i <;> simp
  map_smul' a x := by ext i <;> simp

private def dotForm (n : ℕ) : LinearMap.BilinForm Trit (TritWord n) :=
  (pauliForm n).comp (translationLabel n) (phaseLabel n)

private theorem dotForm_eq_sum {n : ℕ} (x y : TritWord n) : dotForm n x y = ∑ i, x i * y i := by
  change commutation (translationLabel n x) (phaseLabel n y) = _
  unfold commutation
  apply sum_congr rfl
  intro i _
  change x i * y i - (0 : Trit) * 0 = _
  rw [mul_zero, sub_zero]

private theorem dotForm_comm {n : ℕ} (x y : TritWord n) : dotForm n x y = dotForm n y x := by
  simp only [dotForm_eq_sum, mul_comm]

private theorem dotForm_nondegenerate (n : ℕ) : (dotForm n).Nondegenerate := by
  classical
  have hz (x : TritWord n) (h : ∀ y, dotForm n x y = 0) : x = 0 := by
    funext i
    have hi := h (Pi.single i 1)
    rw [dotForm_eq_sum, sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  exact ⟨hz, fun x h => hz x fun y => (dotForm_comm x y).trans (h y)⟩

private theorem mem_dot_orthogonal_iff {n : ℕ} {L : Submodule Trit (PauliLabel n)}
    (hL : IsIsotropic L) (hd : Module.finrank Trit L = n) (z : TritWord n) :
    z ∈ (dotForm n).orthogonal (L.map (translationPart n)) ↔ phaseLabel n z ∈ L := by
  have hcentral : phaseLabel n z ∈ L ↔ ∀ u ∈ L, commutation (phaseLabel n z) u = 0 := by
    nth_rw 1 [← pauliCentralizer_eq_of_maximal hL hd]
    exact mem_pauliCentralizer
  rw [hcentral]
  constructor
  · intro hz u hu
    have h := hz (translationPart n u) (Submodule.mem_map_of_mem hu)
    have he : commutation (phaseLabel n z) u = -dotForm n (translationPart n u) z := by
      rw [dotForm_eq_sum, commutation, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      change (0 : Trit) * (u i).2 - z i * (u i).1 = -((u i).1 * z i)
      ring
    rw [he, h, neg_zero]
  · intro hz v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    have h := hz u hu
    unfold commutation at h
    change (∑ i : Fin n, ((0 : Trit) * (u i).2 - z i * (u i).1)) = 0 at h
    simp only [zero_mul, zero_sub, sum_neg_distrib, neg_eq_zero] at h
    change dotForm n (translationPart n u) z = 0
    rw [dotForm_eq_sum]
    change (∑ i : Fin n, (u i).1 * z i) = 0
    simpa only [mul_comm] using h

private theorem equal_dot_of_nonzero {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (φ : StateVector n 3) (x y : Config n 3) (hx : φ x ≠ 0) (hy : φ y ≠ 0)
    (z : TritWord n) {c : ℂ} (he : weylMatrix ζ (phaseLabel n z) *ᵥ (φ : Config n 3 → ℂ) =
      c • (φ : Config n 3 → ℂ)) :
    dotForm n (configurationTrits n x) z = dotForm n (configurationTrits n y) z := by
  have hshift (v : Config n 3) : weylShift (phaseLabel n z) v = v := by
    apply (configurationTrits n).injective
    rw [configurationTrits_weylShift]
    exact add_zero _
  have hchar (v : Config n 3) (hv : φ v ≠ 0) :
      ternaryCharacter ζ (dotForm n (configurationTrits n v) z) = c := by
    apply mul_right_cancel₀ hv
    rw [dotForm_eq_sum]
    have h := weyl_mulVec_shift hζ.pow_eq_one (phaseLabel n z) (φ : Config n 3 → ℂ) v
    rw [hshift v, he] at h
    change c * φ v = ternaryCharacter ζ (∑ i, z i * configurationTrits n v i) * φ v at h
    simpa only [mul_comm (z _) (configurationTrits n v _)] using h.symm
  apply ZMod.val_injective 3
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((hchar x hx).trans (hchar y hy).symm)

private theorem same_norm_of_translation {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (φ : StateVector n 3) (hφ : ‖φ‖ = 1) (u : PauliLabel n) {c : ℂ}
    (he : weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = c • (φ : Config n 3 → ℂ))
    (y : Config n 3) : ‖φ (weylShift u y)‖ = ‖φ y‖ := by
  have hc := weyl_eigenvalue_cube_one hζ.pow_eq_one u φ hφ he
  have hc' : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc (by decide)
  have h := weyl_mulVec_shift hζ.pow_eq_one u (φ : Config n 3 → ℂ) y
  rw [he] at h
  have hn := congrArg norm h
  change ‖c * φ (weylShift u y)‖ = ‖ternaryCharacter ζ _ * φ y‖ at hn
  simpa only [norm_mul, hc', ternaryCharacter_norm hζ.pow_eq_one, one_mul] using hn

/-- A unit stabilizer state is flat on one coset of its translation subspace. -/
theorem stabilizer_support_coset {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (L : Submodule Trit (PauliLabel n)) (hL : IsIsotropic L) (hd : Module.finrank Trit L = n)
    (φ : StateVector n 3) (hφ : ‖φ‖ = 1)
    (he : ∀ u ∈ L, ∃ c : ℂ, weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = c • (φ : Config n 3 → ℂ)) :
    ∃ x₀ : Config n 3, φ x₀ ≠ 0 ∧ ∀ x : Config n 3,
      (φ x ≠ 0 ↔ configurationTrits n x - configurationTrits n x₀ ∈ L.map (translationPart n)) ∧
      (φ x ≠ 0 → ‖φ x‖ = ‖φ x₀‖) := by
  classical
  let H := L.map (translationPart n)
  let F := configurationTrits n
  have hφ0 : (φ : Config n 3 → ℂ) ≠ 0 := by
    intro hz
    have heq : φ = 0 := PiLp.ext (congrFun hz)
    rw [heq, norm_zero] at hφ
    norm_num at hφ
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hφ0
  have hmove (x : Config n 3) (hx : F x - F x₀ ∈ H) : ‖φ x‖ = ‖φ x₀‖ := by
    obtain ⟨u, hu, hut⟩ := Submodule.mem_map.mp hx
    obtain ⟨c, heig⟩ := he u hu
    have hshift : weylShift u x₀ = x := by
      apply F.injective
      change configurationTrits n (weylShift u x₀) = configurationTrits n x
      rw [configurationTrits_weylShift]
      change F x₀ + translationPart n u = F x
      rw [hut, add_sub_cancel]
    rw [← hshift]
    exact same_norm_of_translation hζ φ hφ u heig x₀
  have hsupport (x : Config n 3) : φ x ≠ 0 ↔ F x - F x₀ ∈ H := by
    constructor
    · intro hx
      have hRefl : (dotForm n).IsRefl := fun a b h => (dotForm_comm b a).trans h
      rw [← (dotForm n).orthogonal_orthogonal (dotForm_nondegenerate n) hRefl H]
      intro z hz
      obtain ⟨c, hc⟩ := he _ ((mem_dot_orthogonal_iff hL hd z).mp hz)
      have h := equal_dot_of_nonzero hζ φ x x₀ hx hx₀ z hc
      rw [dotForm_comm (configurationTrits n x), dotForm_comm (configurationTrits n x₀)] at h
      change dotForm n z (F x - F x₀) = 0
      rw [map_sub, h, sub_self]
    · intro h hz
      exact hx₀ (norm_eq_zero.mp (by simpa only [hz, norm_zero] using (hmove x h).symm))
  exact ⟨x₀, hx₀, fun x => ⟨hsupport x, fun hx => hmove x ((hsupport x).mp hx)⟩⟩

/-- The size of the support of a unit stabilizer state is a power of three. -/
theorem stabilizer_support_flat_and_ternary {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (L : Submodule Trit (PauliLabel n)) (hL : IsIsotropic L) (hd : Module.finrank Trit L = n)
    (φ : StateVector n 3) (hφ : ‖φ‖ = 1)
    (he : ∀ u ∈ L, ∃ c : ℂ, weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = c • (φ : Config n 3 → ℂ)) :
    (∃ m : ℝ, 0 < m ∧ ∀ x : Config n 3, φ x ≠ 0 → ‖φ x‖^2 = m) ∧
      ∃ k : ℕ, ((univ : Finset (Config n 3)).filter (fun x => φ x ≠ 0)).card = 3^k := by
  classical
  let H := L.map (translationPart n)
  let F := configurationTrits n
  obtain ⟨x₀, hx₀, h⟩ := stabilizer_support_coset hζ L hL hd φ hφ he
  have hsupport (x : Config n 3) : φ x ≠ 0 ↔ F x - F x₀ ∈ H := (h x).1
  refine ⟨⟨‖φ x₀‖^2, pow_pos (norm_pos_iff.mpr hx₀) _, fun x hx => by rw [(h x).2 hx]⟩,
    Module.finrank Trit H, ?_⟩
  let s := (univ : Finset (Config n 3)).filter (fun x => φ x ≠ 0)
  let fromOrbit (a : H) : s := ⟨F.symm (F x₀ + a.val), by
    apply mem_filter.mpr
    refine ⟨mem_univ _, (hsupport _).mpr ?_⟩
    rw [Equiv.apply_symm_apply, add_comm, add_sub_cancel_right]
    exact a.property⟩
  let e : H ≃ s := Equiv.ofBijective fromOrbit ⟨by
    intro a b hab
    apply Subtype.ext
    exact add_left_cancel (F.symm.injective (congrArg Subtype.val hab)), by
    intro x
    refine ⟨⟨F x.val - F x₀, (hsupport x.val).mp (mem_filter.mp x.property).2⟩, ?_⟩
    apply Subtype.ext
    apply F.injective
    change F (F.symm (F x₀ + (F x.val - F x₀))) = F x.val
    rw [Equiv.apply_symm_apply, add_sub_cancel]⟩
  let inst : Fintype H := Fintype.ofFinite H
  change s.card = _
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Module.card_eq_pow_finrank (K := Trit)]
  exact congrArg (fun t : ℕ => t ^ Module.finrank Trit H) (ZMod.card 3)

/-- Applying arbitrary prime-power phases of prime other than three to an
eleven-qutrit stabilizer reference cannot produce an AME state. -/
theorem no_primePower_stabilizer_mask (hD : DanielsenDistanceBound)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ 3) {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) (r : ℕ)
    (hη : IsPrimitiveRoot η (p^(r+1))) (L : Submodule Trit (PauliLabel 11))
    (hL : IsIsotropic L) (hd : Module.finrank Trit L = 11)
    (φ : StateVector 11 3) (hφ : ‖φ‖ = 1)
    (he : ∀ u ∈ L, ∃ c : ℂ, weylMatrix ζ u *ᵥ (φ : Config 11 3 → ℂ) = c • (φ : Config 11 3 → ℂ))
    (a : Config 11 3 → ℕ) : ¬ IsAME (maskedState φ (fun x => η^a x)) := by
  obtain ⟨⟨m, hm, hf⟩, k, hk⟩ := stabilizer_support_flat_and_ternary hζ L hL hd φ hφ he
  refine no_primePower_masked_stabilizer hD hζ r hη L hd hL φ hφ hm hf ?_ he a
  rw [hk]
  intro h
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp
    ((Fact.out : p.Prime).dvd_of_dvd_pow h))

private def polarPhase {n : ℕ} (B : LinearMap.BilinForm Trit (TritWord n)) :
    TritWord n →ₗ[Trit] TritWord n where
  toFun x i := B x (Pi.single i 1) + B (Pi.single i 1) x
  map_add' x y := by
    funext i
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    abel
  map_smul' a x := by
    funext i
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_add, RingHom.id_apply]

private theorem dotForm_polarPhase {n : ℕ} (B : LinearMap.BilinForm Trit (TritWord n))
    (a x : TritWord n) : dotForm n x (polarPhase B a) = B a x + B x a := by
  classical
  have hsum : ∑ i : Fin n, x i • Pi.single i 1 = x := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  calc
    _ = (∑ i, x i * B a (Pi.single i 1)) + ∑ i, x i * B (Pi.single i 1) a := by
      simp only [dotForm_eq_sum, polarPhase, LinearMap.coe_mk, AddHom.coe_mk, mul_add, sum_add_distrib]
    _ = B a (∑ i : Fin n, x i • Pi.single i 1) + B (∑ i : Fin n, x i • Pi.single i 1) a := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = _ := by rw [hsum]

private def quadraticLabels {n : ℕ} (C : Submodule Trit (TritWord n))
    (B : LinearMap.BilinForm Trit (TritWord n)) :
    (C × (dotForm n).orthogonal C) →ₗ[Trit] PauliLabel n :=
  (translationLabel n + (phaseLabel n).comp (polarPhase B)).comp (C.subtype.comp (LinearMap.fst Trit C _)) +
    (phaseLabel n).comp (((dotForm n).orthogonal C).subtype.comp (LinearMap.snd Trit C _))

private theorem quadraticLabels_apply {n : ℕ} (C : Submodule Trit (TritWord n))
    (B : LinearMap.BilinForm Trit (TritWord n)) (p : C × (dotForm n).orthogonal C) (i : Fin n) :
    quadraticLabels C B p i = (p.1.val i, polarPhase B p.1.val i + p.2.val i) := by
  change (p.1.val i + 0 + 0, 0 + polarPhase B p.1.val i + p.2.val i) = _
  simp

private theorem quadraticLabels_injective {n : ℕ} (C : Submodule Trit (TritWord n))
    (B : LinearMap.BilinForm Trit (TritWord n)) : Function.Injective (quadraticLabels C B) := by
  intro p q h
  have hh (i : Fin n) := congrFun h i
  simp only [quadraticLabels_apply] at hh
  have ha : p.1 = q.1 := Subtype.ext (funext fun i => congrArg Prod.fst (hh i))
  apply Prod.ext ha
  apply Subtype.ext
  funext i
  have hb := congrArg Prod.snd (hh i)
  change polarPhase B p.1.val i + p.2.val i = polarPhase B q.1.val i + q.2.val i at hb
  rw [ha] at hb
  exact add_left_cancel hb

private theorem quadraticLabels_pairing {n : ℕ} (C : Submodule Trit (TritWord n))
    (B : LinearMap.BilinForm Trit (TritWord n)) (p q : C × (dotForm n).orthogonal C) :
    commutation (quadraticLabels C B p) (quadraticLabels C B q) = 0 := by
  have h (u v : C × (dotForm n).orthogonal C) :
      (∑ i : Fin n, (quadraticLabels C B u i).1 * (quadraticLabels C B v i).2) =
        B v.1.val u.1.val + B u.1.val v.1.val := by
    have hz : dotForm n u.1.val v.2.val = 0 := v.2.property _ u.1.property
    simp only [quadraticLabels_apply, mul_add, sum_add_distrib, ← dotForm_eq_sum,
      dotForm_polarPhase, hz, add_zero]
  unfold commutation
  simp only [sum_sub_distrib, mul_comm (quadraticLabels C B p _).2, h]
  ring

/-- A reference with quadratic phase and constant modulus on an affine ternary support. -/
noncomputable def quadraticReference {n : ℕ} (ζ : ℂ) (C : Submodule Trit (Fin n → Trit))
    (origin : Config n 3) (B : LinearMap.BilinForm Trit (Fin n → Trit)) (α : ℂ) : StateVector n 3 := by
  classical
  exact mkStateVector fun x =>
    let t := configurationTrits n x - configurationTrits n origin
    if t ∈ C then α * ternaryCharacter ζ (B t t) else 0

private theorem quadraticReference_eigenvector {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (C : Submodule Trit (TritWord n)) (origin : Config n 3)
    (B : LinearMap.BilinForm Trit (TritWord n)) (α : ℂ) (p : C × (dotForm n).orthogonal C) :
    ∃ z : ℂ, weylMatrix ζ (quadraticLabels C B p) *ᵥ
      (quadraticReference ζ C origin B α : Config n 3 → ℂ) =
      z • (quadraticReference ζ C origin B α : Config n 3 → ℂ) := by
  classical
  let F := configurationTrits n
  let u := quadraticLabels C B p
  let a := p.1.val
  let z := polarPhase B a + p.2.val
  let o := F origin
  let φ := quadraticReference ζ C origin B α
  refine ⟨ternaryCharacter ζ (dotForm n o z - B a a), ?_⟩
  funext x
  obtain ⟨y,rfl⟩ := (weylShift u).surjective x
  rw [weyl_mulVec_shift hζ]
  let t := F y - o
  have hT : F (weylShift u y)-o = t+a := by
    rw [show F (weylShift u y) = F y+a by
      rw [configurationTrits_weylShift]; congr 1; funext i; exact congrArg Prod.fst (quadraticLabels_apply C B p i)]
    dsimp [t]
    abel
  have hphase : (∑ i : Fin n, (u i).2 * F y i) = dotForm n (F y) z := by
    rw [dotForm_eq_sum]
    apply sum_congr rfl
    intro i _
    rw [show (u i).2 = z i from congrArg Prod.snd (quadraticLabels_apply C B p i), mul_comm]
  change ternaryCharacter ζ (∑ i, (u i).2 * F y i) * φ y =
    ternaryCharacter ζ (dotForm n o z-B a a) * φ (weylShift u y)
  rw [hphase]
  change ternaryCharacter ζ _ * (if t ∈ C then α*ternaryCharacter ζ (B t t) else 0) =
    ternaryCharacter ζ _ * (if F (weylShift u y)-o ∈ C then
      α*ternaryCharacter ζ (B (F (weylShift u y)-o) (F (weylShift u y)-o)) else 0)
  rw [hT]
  have hC : t+a ∈ C ↔ t ∈ C := C.add_mem_iff_left p.1.property
  by_cases ht : t ∈ C
  · rw [if_pos ht, if_pos (hC.mpr ht)]
    have hz : dotForm n t p.2.val = 0 := p.2.property _ ht
    have hfy : F y = t+o := by dsimp [t]; abel
    have hdot : dotForm n (F y) z = B a t + B t a + dotForm n o z := by
      rw [hfy, map_add (dotForm n) t o, LinearMap.add_apply]
      change dotForm n t (polarPhase B a + p.2.val) + _ = _
      rw [map_add, dotForm_polarPhase, hz, add_zero]
    calc
      _ = α * ternaryCharacter ζ (dotForm n (F y) z + B t t) := by
        rw [ternaryCharacter_add hζ]
        ring
      _ = α * ternaryCharacter ζ (dotForm n o z-B a a + B (t+a) (t+a)) := by
        rw [hdot]
        congr 2
        simp only [map_add, LinearMap.add_apply]
        ring
      _ = _ := by rw [ternaryCharacter_add hζ]; ring
  · rw [if_neg ht, if_neg (fun h => ht (hC.mp h)), mul_zero, mul_zero]

/-- The quadratic reference on any affine support has a maximal isotropic
eigenlabel space. The phase form is defined on ambient coordinates. -/
theorem quadraticReference_has_stabilizer {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (C : Submodule Trit (Fin n → Trit)) (origin : Config n 3)
    (B : LinearMap.BilinForm Trit (Fin n → Trit)) (α : ℂ) :
    ∃ L : Submodule Trit (PauliLabel n), IsIsotropic L ∧ Module.finrank Trit L = n ∧
      ∀ u ∈ L, ∃ z : ℂ, weylMatrix ζ u *ᵥ (quadraticReference ζ C origin B α : Config n 3 → ℂ) =
        z • (quadraticReference ζ C origin B α : Config n 3 → ℂ) := by
  let M := quadraticLabels C B
  refine ⟨M.range, ?_, ?_, ?_⟩
  · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    exact quadraticLabels_pairing C B p q
  · rw [LinearMap.finrank_range_of_inj (quadraticLabels_injective C B), Module.finrank_prod,
      (dotForm n).finrank_orthogonal (dotForm_nondegenerate n), Module.finrank_fin_fun]
    have h := Submodule.finrank_le C
    rw [Module.finrank_fin_fun] at h
    change Module.finrank Trit C + (n - Module.finrank Trit C) = n
    omega
  · rintro _ ⟨p,rfl⟩
    exact quadraticReference_eigenvector hζ C origin B α p

theorem quadraticReference_origin {n : ℕ} (ζ : ℂ) (C : Submodule Trit (Fin n → Trit))
    (o : Config n 3) (B : LinearMap.BilinForm Trit (Fin n → Trit)) (α : ℂ) :
    quadraticReference ζ C o B α o = α := by
  classical
  change (if configurationTrits n o - configurationTrits n o ∈ C then
    α * ternaryCharacter ζ (B (configurationTrits n o - configurationTrits n o)
      (configurationTrits n o - configurationTrits n o)) else 0) = _
  simp

theorem bilinearForm_extends_from_submodule {n : ℕ}
    (C : Submodule Trit (Fin n → Trit)) (B : LinearMap.BilinForm Trit C) :
    ∃ B' : LinearMap.BilinForm Trit (Fin n → Trit), ∀ u v : C, B' u.val v.val = B u v := by
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl C
  let f := C.projectionOnto T hT
  refine ⟨B.comp f f, fun u v => ?_⟩
  change B (f u.val) (f v.val) = _
  rw [Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_left]

/-- Arbitrary prime-power phases with prime different from three cannot
turn a normalized affine quadratic reference into an AME(11,3) state. -/
theorem no_primePower_affine_quadratic_mask (hD : DanielsenDistanceBound)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ 3) {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) (r : ℕ)
    (hη : IsPrimitiveRoot η (p^(r+1))) (C : Submodule Trit (Fin 11 → Trit))
    (o : Config 11 3) (B : LinearMap.BilinForm Trit (Fin 11 → Trit)) (α : ℂ)
    (hn : ‖quadraticReference ζ C o B α‖ = 1) (a : Config 11 3 → ℕ) :
    ¬ IsAME (maskedState (quadraticReference ζ C o B α) (fun x => η^a x)) := by
  obtain ⟨L,hL,hd,he⟩ := quadraticReference_has_stabilizer hζ.pow_eq_one C o B α
  exact no_primePower_stabilizer_mask hD hζ hp r hη L hL hd _ hn he a

end AME113Results
