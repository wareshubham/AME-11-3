import AME113Results.StabilizerSupport

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

/-- Reflect a computational label about a chosen origin of the ternary space. -/
noncomputable def configurationReflection {n : ℕ} (origin x : Config n 3) : Config n 3 :=
  let F := configurationTrits n
  F.symm (F origin + F origin - F x)

/-- An antipodal root-of-unity mask on a stabilizer reference cannot give an
AME(11,3) state. The origin can be any label in the reference support. -/
theorem no_antipodal_stabilizer_mask (hD : DanielsenDistanceBound)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ 3) {N : ℕ} (hη : IsPrimitiveRoot η N) (hN : 0 < N)
    (L : Submodule Trit (PauliLabel 11)) (hL : IsIsotropic L) (hd : Module.finrank Trit L = 11)
    (φ : StateVector 11 3) (hφ : ‖φ‖ = 1)
    (he : ∀ u ∈ L, ∃ c : ℂ, weylMatrix ζ u *ᵥ (φ : Config 11 3 → ℂ) = c • (φ : Config 11 3 → ℂ))
    (origin : Config 11 3) (horigin : φ origin ≠ 0) (a : Config 11 3 → ℕ)
    (hanti : ∀ x : Config 11 3, φ x ≠ 0 →
      η^a (configurationReflection origin x) = star (η^a x)) :
    ¬ IsAME (maskedState φ (fun x => η^a x)) := by
  classical
  intro hame
  obtain ⟨u, hu, hu0, hwt⟩ := hD L hd hL
  obtain ⟨z, hz⟩ := he u hu
  have hzn : z ≠ 0 := by
    have h := weyl_eigenvalue_cube_one hζ.pow_eq_one u φ hφ hz
    intro hz0
    simp [hz0] at h
  obtain ⟨x₀, hx₀, hcoset⟩ := stabilizer_support_coset hζ L hL hd φ hφ he
  let F := configurationTrits 11
  let H := L.map (translationPart 11)
  let R := configurationReflection origin
  let T := weylShift u
  let d := translationPart 11 u
  have hdmem : d ∈ H := Submodule.mem_map_of_mem hu
  have hsupp (x : Config 11 3) : φ x ≠ 0 ↔ F x - F origin ∈ H := by
    have ho : F origin - F x₀ ∈ H := (hcoset origin).1.mp horigin
    constructor
    · intro hx
      have h : F x - F x₀ ∈ H := (hcoset x).1.mp hx
      convert H.sub_mem h ho using 1
      abel
    · intro hx
      apply (hcoset x).1.mpr
      change F x - F x₀ ∈ H
      convert H.add_mem hx ho using 1
      abel
  have hT (x : Config 11 3) : F (T.symm x) = F x - d := by
    have h := configurationTrits_weylShift u (T.symm x)
    change F (T (T.symm x)) = F (T.symm x) + d at h
    rw [T.apply_symm_apply] at h
    exact eq_sub_of_add_eq h.symm
  have hR (x : Config 11 3) : F (R x) = F origin + F origin - F x :=
    F.apply_symm_apply _
  let J (x : Config 11 3) := R (T.symm x)
  have hJ (x : Config 11 3) : F (J x) = F origin + F origin - (F x - d) := by
    change F (R (T.symm x)) = _
    rw [hR, hT]
  let fixed := T.symm origin
  have hf (x : Config 11 3) : J x = x ↔ x = fixed := by
    constructor
    · intro hx
      apply F.injective
      change F x = F (T.symm origin)
      rw [hT]
      have h := hJ x
      rw [hx] at h
      funext i
      have hi := congrFun h i
      change F x i = F origin i + F origin i - (F x i - d i) at hi
      exact ((show ∀ x c t : Trit, c+c-(x-t)=x ↔ x=c-t by decide) _ _ _).mp hi.symm
    · rintro rfl
      apply F.injective
      rw [hJ]
      change F origin + F origin - (F (T.symm origin) - d) = F (T.symm origin)
      rw [hT]
      funext i
      exact ((show ∀ x c t : Trit, c+c-(x-t)=x ↔ x=c-t by decide) _ _ _).mpr rfl
  have hinv : Function.Involutive J := by
    intro x
    apply F.injective
    rw [hJ, hJ]
    abel
  have hjt (x : Config 11 3) : T.symm (J x) = R x := by
    apply F.injective
    rw [hT, hJ, hR]
    abel
  let s := (univ : Finset (Config 11 3)).filter (fun x => φ x ≠ 0)
  have hs (x : Config 11 3) : x ∈ s ↔ F x - F origin ∈ H := by
    rw [← hsupp]
    simp [s]
  have hfixmem : fixed ∈ s := by
    apply (hs fixed).mpr
    change F (T.symm origin) - F origin ∈ H
    rw [hT]
    convert H.neg_mem hdmem using 1
    abel
  have hJmem (x : Config 11 3) (hx : x ∈ s) : J x ∈ s := by
    rw [hs] at hx ⊢
    rw [hJ]
    convert H.sub_mem hdmem hx using 1
    abel
  have hTsupp (x : Config 11 3) (hx : x ∈ s) : φ (T.symm x) ≠ 0 := by
    apply (hsupp _).mpr
    rw [hT]
    convert H.sub_mem ((hs x).mp hx) hdmem using 1
    abel
  let exponent (x : Config 11 3) := (N-1)*a x + a (T.symm x)
  have heq (x : Config 11 3) : η^exponent x = star (η^a x) * η^a (T.symm x) := by
    change η^((N-1)*a x + a (T.symm x)) = _
    rw [pow_add, ← conj_pow_eq_pow_mul hη.pow_eq_one hN]
  have heqJ (x : Config 11 3) (hx : x ∈ s) : η^exponent (J x) = η^exponent x := by
    have hx' : φ x ≠ 0 := (mem_filter.mp hx).2
    rw [heq, heq, hjt, hanti x hx']
    change star (η^a (R (T.symm x))) * star (η^a x) = _
    rw [hanti (T.symm x) (hTsupp x hx), star_star, mul_comm]
  have hnon := phaseSum_nonzero_of_involution s hfixmem J hinv hJmem (fun x _ => hf x)
    hη hN exponent heqJ
  have hflat (x : Config 11 3) (hx : φ x ≠ 0) : ‖φ x‖^2 = ‖φ x₀‖^2 := by
    rw [(hcoset x).2 hx]
  have h := expectation_weyl_masked_flat hζ.pow_eq_one u φ hz hflat (fun x => η^a x)
  rw [ame_weyl_expectation_zero hame hζ hu0 hwt] at h
  have he' : (∑ x ∈ s, star (η^a x) * η^a (T.symm x)) = ∑ x ∈ s, η^exponent x := by
    simp_rw [heq]
  rw [he'] at h
  exact (mul_ne_zero hzn (mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero _
    (norm_ne_zero_iff.mpr hx₀))) hnon)) h.symm

/-- An antipodal root-of-unity mask cannot produce an AME(11,3) state on
an affine support with a normalized quadratic reference. -/
theorem no_antipodal_affine_quadratic_mask (hD : DanielsenDistanceBound)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ 3) {N : ℕ} (hη : IsPrimitiveRoot η N) (hN : 0 < N)
    (C : Submodule Trit (Fin 11 → Trit)) (o : Config 11 3)
    (B : LinearMap.BilinForm Trit (Fin 11 → Trit)) {α : ℂ} (hα : α ≠ 0)
    (hn : ‖quadraticReference ζ C o B α‖ = 1) (a : Config 11 3 → ℕ)
    (hanti : ∀ x : Config 11 3, quadraticReference ζ C o B α x ≠ 0 →
      η^a (configurationReflection o x) = star (η^a x)) :
    ¬ IsAME (maskedState (quadraticReference ζ C o B α) (fun x => η^a x)) := by
  obtain ⟨L,hL,hd,he⟩ := quadraticReference_has_stabilizer hζ.pow_eq_one C o B α
  have ho : quadraticReference ζ C o B α o ≠ 0 := by rwa [quadraticReference_origin]
  exact no_antipodal_stabilizer_mask hD hζ hη hN L hL hd _ hn he o ho a hanti

end AME113Results
