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

end AME113Results
