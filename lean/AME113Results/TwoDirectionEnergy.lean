import Mathlib.Tactic

/-! The exact factor-two lower bound for a unit direction in a leading spectral plane. -/

namespace AME113Results.TwoDirectionEnergy

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_split_two (f : ι → ℝ) (p q : ι) (hpq : p ≠ q) :
    (∑ i, f i) = f p+f q+∑ i ∈ (univ.erase p).erase q, f i := by
  have h1 := sum_erase_add (s := (univ : Finset ι)) f (mem_univ p)
  have h2 := sum_erase_add (s := (univ.erase p : Finset ι)) f
    (mem_erase.mpr ⟨hpq.symm, mem_univ q⟩)
  linarith

/-- The weighted commutator energy dominates twice the second eigenvalue
 times the commutator energy of a unit vector in the top-two plane. -/
theorem leading_plane_bound (w : ι → ℝ) (E : ι → ι → ℝ) (F : ι → ℝ)
    (p q : ι) (hpq : p ≠ q) (a b : ℝ) (hab : a^2+b^2 = 1)
    (hw : ∀ i, 0 ≤ w i) (horder : w q ≤ w p)
    (hE : ∀ i j, 0 ≤ E i j) (hsym : ∀ i j, E i j = E j i)
    (hdiag : ∀ i, E i i = 0)
    (hFp : F p = b^2*E p q) (hFq : F q = a^2*E p q)
    (hF : ∀ i, i ≠ p → i ≠ q → F i ≤ E p i+E q i) :
    2*w q*(∑ i, w i*F i) ≤ ∑ i, ∑ j, w i*w j*E i j := by
  let T : Finset ι := (univ.erase p).erase q
  have hT (i : ι) (hi : i ∈ T) : i ≠ p ∧ i ≠ q :=
    ⟨(mem_erase.mp (mem_erase.mp hi).2).1, (mem_erase.mp hi).1⟩
  have hrow (i : ι) :
      w i*w p*E i p+w i*w q*E i q ≤ ∑ j, w i*w j*E i j := by
    rw [sum_split_two (fun j => w i*w j*E i j) p q hpq]
    have hn : 0 ≤ ∑ j ∈ T, w i*w j*E i j :=
      sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (hE i j))
    linarith
  have hp : (∑ j, w p*w j*E p j) =
      w p*w q*E p q+∑ j ∈ T, w p*w j*E p j := by
    rw [sum_split_two (fun j => w p*w j*E p j) p q hpq, hdiag p]
    simp [T]
  have hq : (∑ j, w q*w j*E q j) =
      w p*w q*E p q+∑ j ∈ T, w q*w j*E q j := by
    rw [sum_split_two (fun j => w q*w j*E q j) p q hpq, hdiag q, hsym q p]
    simp only [mul_zero, add_zero, T]
    ring
  have htail : (∑ i ∈ T, (w i*w p*E i p+w i*w q*E i q)) ≤
      ∑ i ∈ T, ∑ j, w i*w j*E i j := sum_le_sum (fun i _ => hrow i)
  have he : (∑ i ∈ T, (w i*w p*E i p+w i*w q*E i q)) =
      (∑ i ∈ T, w p*w i*E p i)+(∑ i ∈ T, w q*w i*E q i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hsym i p, hsym i q]
    ring
  rw [he] at htail
  have hW : 2*(w p*w q*E p q+(∑ i ∈ T, w p*w i*E p i)+(∑ i ∈ T, w q*w i*E q i)) ≤
      ∑ i, ∑ j, w i*w j*E i j := by
    rw [sum_split_two (fun i => ∑ j, w i*w j*E i j) p q hpq, hp, hq]
    linarith
  have htop : w q*(w p*F p+w q*F q) ≤ w p*w q*E p q := by
    rw [hFp,hFq]
    have hn : 0 ≤ w q*(w p-w q)*a^2*E p q :=
      mul_nonneg (mul_nonneg (mul_nonneg (hw q) (sub_nonneg.mpr horder))
        (sq_nonneg a)) (hE p q)
    have heq : w p*w q*E p q - w q*(w p*(b^2*E p q)+w q*(a^2*E p q)) =
        w q*(w p-w q)*a^2*E p q := by
      have h := congrArg (fun t : ℝ => w p*w q*E p q*t) hab
      nlinarith only [h]
    linarith
  have hterm (i : ι) (hi : i ∈ T) :
      w q*(w i*F i) ≤ w p*w i*E p i+w q*w i*E q i := by
    have hf := hF i (hT i hi).1 (hT i hi).2
    have h1 := mul_le_mul_of_nonneg_left hf (mul_nonneg (hw q) (hw i))
    have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr horder) (hw i)) (hE p i)
    nlinarith
  have hterms := sum_le_sum (fun i hi => hterm i hi)
  simp only [← mul_sum, sum_add_distrib] at hterms
  have hS : w q*(∑ i, w i*F i) ≤
      w p*w q*E p q+(∑ i ∈ T, w p*w i*E p i)+(∑ i ∈ T, w q*w i*E q i) := by
    rw [sum_split_two (fun i => w i*F i) p q hpq]
    linarith
  nlinarith

end AME113Results.TwoDirectionEnergy
