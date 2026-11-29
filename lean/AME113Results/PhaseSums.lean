import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Field.ZMod

/-! The root-of-unity nonvanishing arguments used by the phase exclusions. -/

namespace AME113Results

open scoped Polynomial
open Polynomial

/-- A sum of powers of a primitive prime-power root cannot vanish unless the
number of terms is divisible by the underlying prime. -/
theorem primePower_phaseSum_nonzero {K : Type*} [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime] (r : ℕ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ (r+1))) (e : ι → ℕ)
    (hn : ¬ p ∣ Fintype.card ι) :
    ∑ i, ζ ^ e i ≠ 0 := by
  intro hz
  let F : ℤ[X] := ∑ i, X ^ e i
  have he : aeval ζ F = 0 := by simpa [F] using hz
  have hpos : 0 < p ^ (r+1) := pow_pos (Fact.out : p.Prime).pos _
  have hd : cyclotomic (p ^ (r+1)) ℤ ∣ F := by
    rw [cyclotomic_eq_minpoly hζ hpos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hpos) he
  obtain ⟨Q, hQ⟩ := hd
  have hf1 : F.eval 1 = (Fintype.card ι : ℤ) := by simp [F, eval_finsetSum]
  have hp1 : (p : ℤ) ∣ F.eval 1 := by
    refine ⟨Q.eval 1, ?_⟩
    rw [hQ, eval_mul, eval_one_cyclotomic_prime_pow]
  rw [hf1] at hp1
  exact hn (by exact_mod_cast hp1)

private lemma cyclotomic_coeff_zero_ne_zero {n : ℕ} (hn : 0 < n) :
    (cyclotomic n (ZMod 2)).coeff 0 ≠ 0 := by
  by_cases h1 : n = 1
  · simp [h1, cyclotomic_one]
  · simp [cyclotomic_coeff_zero _ (by omega : 1 < n)]

/-- A vanishing integer sum at a primitive root cannot have exactly one odd
coefficient. The statement is in the polynomial form used for the paired sum. -/
theorem odd_coefficient_aeval_nonzero {K : Type*} [Field K] [CharZero K]
    {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (k : ℕ) (Q : ℤ[X]) :
    aeval ζ (X ^ k + C 2 * Q) ≠ 0 := by
  intro hz
  have hd : cyclotomic n ℤ ∣ X ^ k + C 2 * Q := by
    rw [cyclotomic_eq_minpoly hζ hn]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) hz
  let red : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hred : cyclotomic n (ZMod 2) ∣ (X : (ZMod 2)[X]) ^ k := by
    have hm := map_dvd (Polynomial.mapRingHom red) hd
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      change C (2 : ZMod 2) = 0
      rw [show (2 : ZMod 2) = 0 by decide, map_zero]
    simpa [red, map_cyclotomic, h2] using hm
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow (prime_X (R := ZMod 2)) k).1 hred
  cases i with
  | zero =>
    have hu : IsUnit (cyclotomic n (ZMod 2)) :=
      associated_one_iff_isUnit.mp (by simpa using hi)
    have hd := degree_eq_zero_of_isUnit hu
    rw [degree_cyclotomic] at hd
    have htot := Nat.totient_pos.mpr hn
    exact (by exact_mod_cast (ne_of_gt htot) : (Nat.totient n : WithBot ℕ) ≠ 0) hd
  | succ i =>
    have hx : (X : (ZMod 2)[X]) ∣ cyclotomic n (ZMod 2) :=
      (dvd_pow_self X (Nat.succ_ne_zero i)).trans hi.symm.dvd
    obtain ⟨G, hG⟩ := hx
    apply cyclotomic_coeff_zero_ne_zero hn
    rw [hG]
    simp

/-- A root-of-unity sum invariant under an involution with exactly one
fixed point is nonzero. -/
theorem phaseSum_nonzero_of_involution {K : Type*} [Field K] [CharZero K]
    {α : Type*} [DecidableEq α] (s : Finset α) {a : α} (ha : a ∈ s)
    (J : α → α) (hJ : Function.Involutive J) (hmem : ∀ x ∈ s, J x ∈ s)
    (hfixed : ∀ x ∈ s, J x = x ↔ x = a)
    {ζ : K} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (e : α → ℕ)
    (he : ∀ x ∈ s, ζ^e (J x) = ζ^e x) : ∑ x ∈ s, ζ^e x ≠ 0 := by
  classical
  let b (x : α) : ℕ := e x % n
  have hpow (x : α) : ζ^e x = ζ^b x := pow_eq_pow_mod _ hζ.pow_eq_one
  have hb (x : α) (hx : x ∈ s) : b (J x) = b x :=
    hζ.pow_inj (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by rw [← hpow, ← hpow, he x hx])
  let red : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let F : ℤ[X] := ∑ x ∈ s.erase a, X^b x
  have hmap : F.map red = 0 := by
    have hX : (Polynomial.mapRingHom red) X = X := map_X red
    change (Polynomial.mapRingHom red) F = 0
    simp only [F, map_sum, map_pow, hX]
    apply Finset.sum_involution (fun x _ => J x)
    · intro x hx
      rw [hb x (Finset.mem_of_mem_erase hx), ← two_mul]
      have htwo : (2 : (ZMod 2)[X]) = 0 := by
        change C (2 : ZMod 2) = 0
        rw [show (2 : ZMod 2) = 0 by decide, map_zero]
      rw [htwo, zero_mul]
    · intro x hx _ h
      exact (Finset.ne_of_mem_erase hx) ((hfixed x (Finset.mem_of_mem_erase hx)).mp h)
    · intro x hx
      refine Finset.mem_erase.mpr ⟨?_, hmem x (Finset.mem_of_mem_erase hx)⟩
      intro h
      have hJa := (hfixed a ha).mpr rfl
      exact (Finset.ne_of_mem_erase hx) (hJ.injective (h.trans hJa.symm))
    · intro x _
      exact hJ x
  have hdiv : C (2 : ℤ) ∣ F := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have h := congrArg (fun A : (ZMod 2)[X] => A.coeff i) hmap
    rw [coeff_map, coeff_zero] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  obtain ⟨Q, hQ⟩ := hdiv
  have hsum := Finset.sum_erase_add s (fun x => ζ^b x) ha
  have hz : (∑ x ∈ s, ζ^b x) = aeval ζ (X^b a + C 2 * Q) := by
    rw [← hsum, ← hQ, add_comm, map_add]
    simp [F]
  simp_rw [hpow, hz]
  exact odd_coefficient_aeval_nonzero hζ hn (b a) Q

end AME113Results
