import AME113Results.TwelfthRootNorm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Concrete twelfth roots and the exact norm bound for their sums

This module supplies the arithmetic bridge from a finite table of twelve
unit complex numbers to the integer-coordinate norm theorem. It does not
perform the logical-phase graph enumeration or the Clifford-to-marginal
reduction.
-/

namespace AME113Results.TwelfthRootSums

open AME113Results.TwelfthRootNorm Finset
open scoped BigOperators

noncomputable section

/-- Coefficients in the basis `1, omega, I, I*omega`, ordered by phase angle. -/
def coefficients (k : Fin 12) (j : Fin 4) : ℤ :=
  match k.val, j.val with
  | 0, 0 => 1
  | 1, 3 => -1
  | 2, 0 => 1
  | 2, 1 => 1
  | 3, 2 => 1
  | 4, 1 => 1
  | 5, 2 => 1
  | 5, 3 => 1
  | 6, 0 => -1
  | 7, 3 => 1
  | 8, 0 => -1
  | 8, 1 => -1
  | 9, 2 => -1
  | 10, 1 => -1
  | 11, 2 => -1
  | 11, 3 => -1
  | _, _ => 0

def root (k : Fin 12) : ℂ :=
  value (coefficients k 0) (coefficients k 1) (coefficients k 2) (coefficients k 3)

def otherRoot (k : Fin 12) : ℂ :=
  otherValue (coefficients k 0) (coefficients k 1) (coefficients k 2) (coefficients k 3)

theorem root_normSq (k : Fin 12) : Complex.normSq (root k) = 1 := by
  rw [root, normSq_value]
  fin_cases k <;> norm_num [coefficients]

theorem otherRoot_normSq (k : Fin 12) : Complex.normSq (otherRoot k) = 1 := by
  rw [otherRoot, otherValue, normSq_value]
  fin_cases k <;> norm_num [coefficients]

theorem root_norm (k : Fin 12) : ‖root k‖ = 1 := by
  have h := root_normSq k
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (root k)]

theorem otherRoot_norm (k : Fin 12) : ‖otherRoot k‖ = 1 := by
  have h := otherRoot_normSq k
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (otherRoot k)]

theorem root_zero : root 0 = 1 := by
  apply Complex.ext <;> norm_num [root, coefficients, value]

set_option maxHeartbeats 2000000 in
/-- Successive entries multiply by the primitive 30-degree root. -/
theorem root_mul_step (k : Fin 12) : root k * root 1 = root (k+1) := by
  have hs : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases k <;> apply Complex.ext <;>
    norm_num [root, coefficients, value, Fin.val_add, Complex.mul_re, Complex.mul_im] <;>
    nlinarith

theorem pow_eq_root (n : ℕ) (hn : n < 12) :
    (root 1)^n = root ⟨n,hn⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    have hz : (⟨0,hn⟩ : Fin 12) = 0 := Fin.ext rfl
    rw [hz]
    exact root_zero.symm
  | succ n ih =>
    have hp : n < 12 := by omega
    rw [pow_succ, ih hp, root_mul_step]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one]
    omega

theorem root_pow_twelve : (root 1)^12 = 1 := by
  change (root 1)^(11+1) = 1
  rw [pow_succ, pow_eq_root 11 (by decide), root_mul_step]
  exact root_zero

theorem root_eq_one_iff (k : Fin 12) : root k = 1 ↔ k = 0 := by
  constructor
  · intro h
    fin_cases k
    · rfl
    all_goals
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      norm_num [root, coefficients, value] at hr <;>
        norm_num [root, coefficients, value] at hi
  · rintro rfl
    exact root_zero

/-- The table enumerates the powers of an actual primitive twelfth root. -/
theorem root_one_primitive : IsPrimitiveRoot (root 1) 12 := by
  refine ⟨root_pow_twelve, ?_⟩
  intro n hn
  have hm : (root 1)^(n%12) = 1 := by
    rw [← pow_eq_pow_mod n root_pow_twelve]
    exact hn
  rw [pow_eq_root (n%12) (Nat.mod_lt n (by decide))] at hm
  have hz := (root_eq_one_iff ⟨n%12, Nat.mod_lt n (by decide)⟩).1 hm
  exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val hz)

theorem root_is_twelfth_root (k : Fin 12) : (root k)^12 = 1 := by
  rw [← pow_eq_root k.val k.isLt, ← pow_mul, Nat.mul_comm, pow_mul,
    root_pow_twelve, one_pow]

/-- Every complex twelfth root occurs in the explicit coefficient table. -/
theorem exists_table_root {z : ℂ} (hz : z^12 = 1) :
    ∃ k : Fin 12, root k = z := by
  obtain ⟨n,hn,he⟩ := root_one_primitive.eq_pow_of_pow_eq_one hz
  exact ⟨⟨n,hn⟩, (pow_eq_root n hn).symm.trans he⟩

private theorem value_add (a b c d e f g h : ℤ) :
    value (a+e) (b+f) (c+g) (d+h) = value a b c d + value e f g h := by
  apply Complex.ext <;> simp [value] <;> ring

/-- The integer-coordinate embedding commutes with finite sums. -/
theorem value_sum {ι : Type*} [Fintype ι] (a b c d : ι → ℤ) :
    value (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) =
      ∑ i, value (a i) (b i) (c i) (d i) := by
  classical
  have h (s : Finset ι) :
      value (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) (∑ i ∈ s, d i) =
        ∑ i ∈ s, value (a i) (b i) (c i) (d i) := by
    induction s using Finset.induction_on with
    | empty => apply Complex.ext <;> simp [value]
    | @insert i s his ih =>
      simp only [sum_insert his]
      rw [value_add, ih]
  exact h univ

theorem otherValue_sum {ι : Type*} [Fintype ι] (a b c d : ι → ℤ) :
    otherValue (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) =
      ∑ i, otherValue (a i) (b i) (c i) (d i) := by
  simpa only [otherValue, sum_neg_distrib] using
    value_sum a b (fun i => -c i) (fun i => -d i)

/-- Every nonzero sum of 27 table roots has the exact normalized
separation bound. The second embedding bound is derived, not assumed. -/
theorem normalized_root_sum_lower (f : Fin 27 → Fin 12)
    (hne : (∑ i, root (f i)) ≠ 0) :
    (1 : ℝ) / 531441 ≤ Complex.normSq ((∑ i, root (f i)) / 27) := by
  let a : Fin 27 → ℤ := fun i => coefficients (f i) 0
  let b : Fin 27 → ℤ := fun i => coefficients (f i) 1
  let c : Fin 27 → ℤ := fun i => coefficients (f i) 2
  let d : Fin 27 → ℤ := fun i => coefficients (f i) 3
  have hvalue : value (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) =
      ∑ i, root (f i) := value_sum a b c d
  have hother : otherValue (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) =
      ∑ i, otherRoot (f i) := otherValue_sum a b c d
  have hn : value (∑ i, a i) (∑ i, b i) (∑ i, c i) (∑ i, d i) ≠ 0 := by
    rwa [hvalue]
  have h := normalized_expectation_lower hn (fun i => otherRoot (f i))
    (fun i => otherRoot_norm (f i)) hother
  rwa [hvalue] at h

/-- The arithmetic separation theorem for arbitrary complex twelfth roots;
the input no longer has to be supplied in coefficient-table form. -/
theorem normalized_twelfth_root_sum_lower (u : Fin 27 → ℂ)
    (hu : ∀ i, (u i)^12 = 1) (hne : (∑ i, u i) ≠ 0) :
    (1 : ℝ) / 531441 ≤ Complex.normSq ((∑ i, u i) / 27) := by
  classical
  choose f hf using fun i => exists_table_root (hu i)
  have hs : (∑ i, root (f i)) = ∑ i, u i := by simp_rw [hf]
  have hn : (∑ i, root (f i)) ≠ 0 := by rwa [hs]
  simpa only [hs] using normalized_root_sum_lower f hn

end

end AME113Results.TwelfthRootSums
