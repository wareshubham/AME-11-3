import Mathlib.Tactic

/-! Finite statements for the December archive. No assumption of physical
realizability is built into the scalar moments or the spectral lists. -/
namespace AME113Results.ErasureBounds
open Finset

theorem reflection_cut (a b c d : ℝ)
    (row : 1 + 3^14 * (a - 2*b - c + d) = 0)
    (closure : 1 / 3^15 ≤ d) : a - 2*b - c ≤ -4 / 3^15 := by
  linarith

theorem archived_residual (d : ℝ) (closure : 1 / 3^15 ≤ d) :
    177187327 / 3000000000 ≤ 1 + 3^14 *
      (13999507/239148450000000 - 2*(7622713/239148450000000) -
       416450837/1594323000000000 + d) := by
  linarith

theorem pinned_impossible (d : ℝ) (closure : 1 / 3^15 ≤ d) :
    1 + 3^14 * (13999507/239148450000000 - 2*(7622713/239148450000000) -
       416450837/1594323000000000 + d) ≠ 0 := by
  linarith [archived_residual d closure]

private theorem round_one (y : ℝ) (lo : -1 ≤ y) :
    |y^2 - (if y ≤ -2/3 then 1 else 0)| ≤ 15/4*y^2*(1+y) := by
  split
  · rename_i h
    rw [abs_of_nonpos (by nlinarith : y^2 - 1 ≤ 0)]
    have k : 0 ≤ 15/4*y^2 + y - 1 := by nlinarith [sq_nonneg (y+2/3)]
    nlinarith [mul_nonneg k (show 0 ≤ 1+y by linarith)]
  · rename_i h
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ y+2/3 by linarith)]

theorem integer_gap {n : ℕ} (y : Fin n → ℝ) (lo : ∀ i, -1 ≤ y i) :
    ∃ N : ℕ, |(∑ i, y i ^ 2) - (N : ℝ)| ≤
      15/4 * ∑ i, y i ^ 2 * (1+y i) := by
  refine ⟨∑ i, if y i ≤ -2/3 then 1 else 0, ?_⟩
  push_cast
  rw [← sum_sub_distrib, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  simpa [mul_assoc] using round_one (y i) (lo i)

theorem purity_saturation {n : ℕ} (p : Fin n → ℝ)
    (bounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (tr : ∑ i, p i = 3) :
    (∑ i, p i ^ 2) = 3 ↔ ∀ i, p i = 0 ∨ p i = 1 := by
  have hn : ∀ i, 0 ≤ p i - p i ^ 2 := fun i => by
    nlinarith [mul_nonneg (bounds i).1 (sub_nonneg.mpr (bounds i).2)]
  constructor
  · intro h i
    have hz : ∑ j, (p j - p j ^ 2) = 0 := by rw [sum_sub_distrib, tr, h, sub_self]
    have hi := single_le_sum (s := univ) (f := fun j => p j - p j ^ 2)
      (fun j _ => hn j) (mem_univ i)
    rw [hz] at hi
    change p i - p i ^ 2 ≤ 0 at hi
    have he : p i * (p i - 1) = 0 := by nlinarith [hn i]
    exact (mul_eq_zero.mp he).imp_right sub_eq_zero.mp
  · intro h
    calc
      _ = ∑ i, p i := sum_congr rfl fun i _ => by rcases h i with hi|hi <;> simp [hi]
      _ = 3 := tr

theorem reference_flatness (D L G : ℝ)
    (low : D^2 / 8 ≤ G) (mid : G ≤ L) (high : L ≤ D) :
    L = 0 ↔ D = 0 := by
  constructor <;> intro h <;> nlinarith [sq_nonneg D]

theorem balanced_trace (r : ℝ) (h : 3^4 = 3^9*r) : r = 1/243 := by
  linarith

theorem erased_gram (a b c : ℝ) (ha : 0 ≤ a)
    (q : ∀ t : ℝ, 0 ≤ a*t^2 + 2*b*t + c) : b^2 ≤ a*c := by
  rcases ha.eq_or_lt with h|h
  · by_cases hb : b = 0
    · simp [← h, hb]
    have k := q ((-1-c)/(2*b))
    rw [← h, zero_mul, zero_add, mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) hb : 2*b ≠ 0)] at k
    linarith
  · have k := q (-b/a)
    have eq : a * (a * (-b/a)^2 + 2*b*(-b/a) + c) = a*c-b^2 := by
      field_simp
      ring
    exact sub_nonneg.mp (eq ▸ mul_nonneg ha k : 0 ≤ a*c-b^2)

/-- Entries of the two erased squares agree under partial transpose
on the erased register. The product is expanded over the retained index. -/
theorem traced_square {J B : Type} [Fintype J] [Fintype B]
    (H : J → J → B → B → ℂ) (x y : B) :
    (∑ u, ∑ v, ∑ k, H v u x k * H u v k y) =
    ∑ u, ∑ v, ∑ k, H u v x k * H v u k y := by
  rw [sum_comm]

/-- For a common table of five-cut reductions and erased tests, the forward
contraction and the traced-square identity suffice. Flatness is entrywise. -/
theorem balanced_tests {C B : Type} [DecidableEq B]
    (rho : C → B → B → ℂ) (test : C → Prop)
    (forward : (∀ s x y, rho s x y = if x = y then 1/243 else 0) → ∀ s, test s)
    (traceEq : ∀ s, test s → ∀ x y,
      3^9 * rho s x y = if x = y then 3^4 else 0) :
    (∀ s, test s) ↔ ∀ s x y, rho s x y = if x = y then 1/243 else 0 := by
  refine ⟨?_, forward⟩
  intro ht s x y
  have e := traceEq s (ht s) x y
  split_ifs at e ⊢ <;> linear_combination (norm := ring) e / 19683

/-- The two families of defects are indexed separately. Each reference cut
uses its matched test. Physical Gram inequalities are explicit inputs. -/
theorem matched_tests {I J : Type} (m : J → I) (L : I → ℝ) (D G : J → ℝ)
    (low : ∀ j, D j ^ 2 / 8 ≤ G j) (mid : ∀ j, G j ≤ L (m j))
    (high : ∀ j, L (m j) ≤ D j) (tests : ∀ i, L i = 0) :
    ∀ j, D j = 0 := fun j =>
  (reference_flatness _ _ _ (low j) (mid j) (high j)).mp (tests _)
end AME113Results.ErasureBounds

namespace AME113Results.ErasureBounds

/-- The V,U principal minor of the five-vector Gram of erased child squares.
The hypothesis is positivity on their span with the archived mixed moments. -/
theorem child_square_bound (a v23 t3 c4 vv : ℝ) (hv : 0 ≤ vv)
    (gram : ∀ t : ℝ, 0 ≤ vv*t^2 + 2*(a*(v23/9 - t3/27))*t +
      a*(c4/81 - (1/27)^2)) :
    (a*(v23/9 - t3/27))^2 ≤ vv * (a*(c4/81 - (1/27)^2)) :=
  erased_gram _ _ _ hv gram
end AME113Results.ErasureBounds
