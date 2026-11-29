import AME113Results.PhaseSums
import AME113Results.WeylSpectrum

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

/-- Multiply the computational amplitudes of a vector by a mask. -/
noncomputable def maskedState {n : ℕ} (φ : StateVector n 3)
    (mask : Config n 3 → ℂ) : StateVector n 3 :=
  mkStateVector fun x => φ x * mask x

theorem weyl_mulVec_shift {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (f : Config n 3 → ℂ) (y : Config n 3) :
    (weylMatrix ζ u *ᵥ f) (weylShift u y) =
      ternaryCharacter ζ (∑ i, (u i).2 * configurationTrits n y i) * f y := by
  classical
  simp only [Matrix.mulVec, dotProduct, weylMatrix_eq_monomial hζ, (weylShift u).injective.eq_iff,
    ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem expectation_weyl_masked {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (φ : StateVector n 3) {z : ℂ}
    (he : weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = z • (φ : Config n 3 → ℂ))
    (mask : Config n 3 → ℂ) :
    expectation (maskedState φ mask) (weylMatrix ζ u) =
      z * ∑ y : Config n 3, (‖φ (weylShift u y)‖^2 : ℂ) * (star (mask (weylShift u y)) * mask y) := by
  classical
  let β := maskedState φ mask
  unfold expectation
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (weylShift u y)]
  · rw [weylMatrix_eq_monomial hζ, if_pos rfl]
    have hy := congrFun he (weylShift u y)
    rw [weyl_mulVec_shift hζ] at hy
    change ternaryCharacter ζ (∑ i, (u i).2 * configurationTrits n y i) * φ y =
      z * φ (weylShift u y) at hy
    change star (φ (weylShift u y) * mask (weylShift u y)) *
      ternaryCharacter ζ (∑ i, (u i).2 * configurationTrits n y i) * (φ y * mask y) = _
    simp only [star_mul, ← Complex.ofReal_pow, ← AME113.mul_star_self_eq]
    linear_combination (star (φ (weylShift u y)) * star (mask (weylShift u y)) * mask y) * hy
  · intro x _ hx
    simp [weylMatrix_eq_monomial hζ, hx]
  · simp

theorem expectation_weyl_masked_flat {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (φ : StateVector n 3) {z : ℂ}
    (he : weylMatrix ζ u *ᵥ (φ : Config n 3 → ℂ) = z • (φ : Config n 3 → ℂ))
    {m : ℝ} (hflat : ∀ x : Config n 3, φ x ≠ 0 → ‖φ x‖^2 = m)
    (mask : Config n 3 → ℂ) :
    expectation (maskedState φ mask) (weylMatrix ζ u) = z * ((m : ℂ) *
      ∑ x with φ x ≠ 0, star (mask x) * mask ((weylShift u).symm x)) := by
  classical
  let T := weylShift u
  let s := (univ : Finset (Config n 3)).filter (fun x => φ x ≠ 0)
  rw [expectation_weyl_masked hζ u φ he]
  congr 1
  calc
    _ = ∑ x : Config n 3, (‖φ x‖^2 : ℂ) * (star (mask x) * mask (T.symm x)) := by
      simpa only [T.apply_symm_apply] using (T.symm.sum_comp (fun y : Config n 3 =>
        (‖φ (T y)‖^2 : ℂ) * (star (mask (T y)) * mask y))).symm
    _ = ∑ x ∈ s, (‖φ x‖^2 : ℂ) * (star (mask x) * mask (T.symm x)) := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ hx
      have hx0 : φ x = 0 := by simpa [s] using hx
      simp [hx0]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [← Complex.ofReal_pow, hflat x (by simpa [s] using hx)]

theorem conj_pow_eq_pow_mul {η : ℂ} {N : ℕ} (hη : η^N = 1) (hN : 0 < N)
    (k : ℕ) : star (η^k) = η^((N-1)*k) := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hη hN.ne'
  have hi : η^(N-1) = η⁻¹ := by
    have hnon : η ≠ 0 := fun h => by simp [h, zero_pow hN.ne'] at hη
    apply mul_right_cancel₀ hnon
    rwa [← pow_succ, Nat.sub_add_cancel hN, inv_mul_cancel₀ hnon]
  rw [pow_mul, hi, Complex.inv_eq_conj hn, star_pow]
  rfl

/-- A prime-power phase mask on a flat stabilizer reference cannot give an
AME(11,3) state when the mask prime is coprime to the reference support size. -/
theorem no_primePower_masked_stabilizer (hD : DanielsenDistanceBound)
    {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ 3) {p : ℕ} [Fact p.Prime] (r : ℕ)
    (hη : IsPrimitiveRoot η (p^(r+1))) (L : Submodule Trit (PauliLabel 11))
    (hd : Module.finrank Trit L = 11) (hL : IsIsotropic L)
    (φ : StateVector 11 3) (hφ : ‖φ‖ = 1) {m : ℝ} (hm : 0 < m)
    (hflat : ∀ x : Config 11 3, φ x ≠ 0 → ‖φ x‖^2 = m)
    (hcard : ¬ p ∣ ((univ : Finset (Config 11 3)).filter (fun x => φ x ≠ 0)).card)
    (he : ∀ u ∈ L, ∃ z : ℂ,
      weylMatrix ζ u *ᵥ (φ : Config 11 3 → ℂ) = z • (φ : Config 11 3 → ℂ))
    (a : Config 11 3 → ℕ) : ¬ IsAME (maskedState φ (fun x => η^a x)) := by
  classical
  intro hame
  obtain ⟨u, hu, hu0, hw⟩ := hD L hd hL
  obtain ⟨z, hz⟩ := he u hu
  have hz3 := weyl_eigenvalue_cube_one hζ.pow_eq_one u φ hφ hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz3
  let s := (univ : Finset (Config 11 3)).filter (fun x => φ x ≠ 0)
  let T := weylShift u
  let N := p^(r+1)
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  let e (x : Config 11 3) := (N-1)*a x + a (T.symm x)
  have hsum : ∑ x ∈ s, η^e x ≠ 0 := by
    have h : (∑ x : s, η^e x.val) ≠ 0 := by
      apply primePower_phaseSum_nonzero r hη
      rwa [Fintype.card_coe]
    rw [sum_subtype s (fun _ => Iff.rfl) (fun x => η^e x)] at *
    exact h
  have h := expectation_weyl_masked_flat hζ.pow_eq_one u φ hz hflat (fun x => η^a x)
  rw [ame_weyl_expectation_zero hame hζ hu0 hw] at h
  have hval : (∑ x ∈ s, star (η^a x) * η^a (T.symm x)) = ∑ x ∈ s, η^e x := by
    apply sum_congr rfl
    intro x _
    rw [conj_pow_eq_pow_mul hη.pow_eq_one hN, ← pow_add]
  rw [hval] at h
  exact (mul_ne_zero hz0 (mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') hsum)) h.symm

end AME113Results
