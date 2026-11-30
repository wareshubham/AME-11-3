import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Finite and arithmetic core of robust parent-projector noncommutation

This module proves the shortening recurrence's numerical consequence, its
monotone induction principle, the incidence double count, and the exact
rounding constants.  The construction of a shortened ternary label space
from approximately commuting quantum projectors remains an analytic input.
In particular `few_low_degree` in the density theorem must be established
by that construction; it is not presented as an unconditional AME theorem.
-/

namespace AME113Results.FourierRobustDensity

open Finset

/-- Cap on the rank of a subgroup shortened to `n` sites. -/
def rankCap (n : ℕ) : ℕ := min 8 (2 * n - 11)

/-- The allowed number of coordinates having one-dimensional image. -/
def admissibleOnes (n r m : ℕ) : Prop :=
  m ≤ n ∧
  (∀ j ∈ range (m + 1), r ≤ j + rankCap (n - j)) ∧
  (n - r = 5 → 3 ≤ r → m ≤ r + 1) ∧
  (m = 0 ∨ r - 1 ≤ rankCap (n - 1)) ∧
  (m = n ∨ r - 2 ≤ rankCap (n - 1))

instance (n r m : ℕ) : Decidable (admissibleOnes n r m) := by
  unfold admissibleOnes
  infer_instance

/-- One step of the shortening recurrence, including inactive coordinates,
the projective-word bound and the ambient number of supports. -/
def shorteningStep (n : ℕ) (previous : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = 0 ∨ rankCap n < r then 0
  else if n ≤ 6 then min (n.choose 6) ((3 ^ r - 1) / 2)
  else
    min (n.choose 6) (min ((3 ^ r - 1) / 2)
      (max (if r ≤ rankCap (n - 1) then previous r else 0)
        (if r = 1 then 0 else
          ((range (n + 1)).filter (admissibleOnes n r)).sup fun m =>
            (m * previous (r - 1) + (n - m) * previous (r - 2)) / (n - 6))))

/-- The recurrence is monotone in every previous count. -/
theorem shorteningStep_mono {f g : ℕ → ℕ} (h : ∀ r, f r ≤ g r) (n r : ℕ) :
    shorteningStep n f r ≤ shorteningStep n g r := by
  unfold shorteningStep
  split_ifs with hzero hsmall hinactive hone <;> try exact le_rfl
  all_goals
    apply min_le_min le_rfl
    apply min_le_min le_rfl
    apply max_le_max
    · first | exact h r | exact le_rfl
    · first
      | exact le_rfl
      | apply Finset.sup_le
        intro m hm
        apply le_trans _ (Finset.le_sup hm)
        exact Nat.div_le_div_right (add_le_add
          (Nat.mul_le_mul_left m (h (r - 1)))
          (Nat.mul_le_mul_left (n - m) (h (r - 2))))

/-- The bound starts from the empty-coordinate row and iterates the same
recurrence as the independent exact Python verifier. -/
def shorteningCap : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, r => shorteningStep (n + 1) (shorteningCap n) r

/-- Any count array satisfying the combinatorial shortening inequalities
is bounded by the explicit recurrence.  This proves the induction, rather
than assuming its final value 159. -/
theorem shortening_recurrence_sound (T : ℕ → ℕ → ℕ)
    (hzero : ∀ r, T 0 r = 0)
    (hstep : ∀ n r, T (n + 1) r ≤ shorteningStep (n + 1) (T n) r) :
    ∀ n r, T n r ≤ shorteningCap n r := by
  intro n
  induction n with
  | zero => intro r; simp [shorteningCap, hzero]
  | succ n ih =>
    intro r
    exact (hstep n r).trans (shorteningStep_mono ih (n + 1) r)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- All nine rank bounds on eleven sites, checked by the Lean kernel. -/
theorem eleven_shortening_table :
    ∀ r : Fin 9, shorteningCap 11 r.val =
      (#[0, 1, 4, 12, 30, 66, 87, 114, 159] : Array ℕ)[r.val]! := by
  decide +kernel

/-- The cap 159 applies to every rank at most eight obeying the recurrence. -/
theorem eleven_support_bound (T : ℕ → ℕ → ℕ)
    (hzero : ∀ r, T 0 r = 0)
    (hstep : ∀ n r, T (n + 1) r ≤ shorteningStep (n + 1) (T n) r)
    (r : Fin 9) : T 11 r.val ≤ 159 := by
  have h := shortening_recurrence_sound T hzero hstep 11 r.val
  rw [eleven_shortening_table r] at h
  have ht : (#[0, 1, 4, 12, 30, 66, 87, 114, 159] : Array ℕ)[r.val]! ≤ 159 := by
    fin_cases r <;> decide
  exact h.trans ht

/-- A graph with 462 vertices and exactly two ends for each edge has at
least 303 selected edges if at most 159 vertices have selected degree below
two.  The degree bound is an explicit geometric input. -/
theorem selected_edge_density
    (incident : Fin 462 → Fin 1386 → Prop) [∀ v e, Decidable (incident v e)]
    (selected : Finset (Fin 1386))
    (two_ends : ∀ e, (univ.filter fun v => incident v e).card = 2)
    (few_low_degree :
      (univ.filter fun v => (selected.filter (incident v)).card < 2).card ≤ 159) :
    303 ≤ selected.card := by
  classical
  have htranspose : (∑ v : Fin 462, (selected.filter (incident v)).card) =
      ∑ e ∈ selected, (univ.filter fun v => incident v e).card := by
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hsum : (∑ v : Fin 462, (selected.filter (incident v)).card) =
      2 * selected.card := by
    rw [htranspose]
    simp [two_ends, Nat.mul_comm]
  have hp (v : Fin 462) : 2 ≤ (selected.filter (incident v)).card +
      (if (selected.filter (incident v)).card < 2 then 2 else 0) := by
    split_ifs <;> omega
  have h := sum_le_sum (s := univ) fun v _ => hp v
  simp only [sum_add_distrib] at h
  rw [hsum] at h
  simp [sum_ite] at h
  simp only [Nat.lt_succ_iff] at few_low_degree
  omega

/-- Exact rational constants used in the analytic rounding argument. -/
def eta : ℚ := 1 / 4645327501
def epsilonSquared : ℚ := 12 * eta / (1 - eta)
def xiSquared : ℚ := 685 ^ 2 * epsilonSquared
def loss : ℚ := 810 * eta / (1 - eta)

set_option maxRecDepth 8192 in
/-- All fourteen nontrivial comparisons from the independent rational checker,
as well as the two displayed exact threshold identities. -/
theorem exact_rounding_constants :
    loss < 1 / 1000 ∧
    4 * loss ^ 2 ≤ 1 / 2 ∧
    104 * loss ^ 2 < 3 / 4 ∧
    53 * loss ^ 2 < 3 / 4 ∧
    6 + 40 * loss ≤ 7 ∧
    (98 * loss) ^ 2 + loss ^ 2 < 1 ∧
    5 * 81 * 7203 * loss ≤ 1 ∧
    8 * epsilonSquared < 1 ∧
    48 * epsilonSquared < 1 / 4 ∧
    36 * epsilonSquared < (1 / 290) ^ 2 ∧
    1 - 3 * 685 ^ 2 * epsilonSquared = 274 / 275 ∧
    16 * xiSquared < 3 ∧
    1 / 3 < 1 - 11 * xiSquared / 3 ∧
    xiSquared < 3 * (1 - 11 * xiSquared / 3) ∧
    xiSquared = 1 / 825 ∧
    2 * eta / 27 = 2 / 125423842527 := by
  norm_num [eta, epsilonSquared, xiSquared, loss]

/-- The exact deficit-to-commutator scaling preserves the strict threshold. -/
theorem threshold_conversion {δ c : ℝ}
    (hscale : c = 2 * δ / 27) (hδ : 1 / 4645327501 < δ) :
    2 / 125423842527 < c := by
  rw [hscale]
  linarith

/-- The quantitative density conclusion, with the construction of the
low-degree bound and the operator identity isolated as explicit inputs. -/
theorem robust_density
    (incident : Fin 462 → Fin 1386 → Prop) [∀ v e, Decidable (incident v e)]
    (δ c : Fin 1386 → ℝ)
    (two_ends : ∀ e, (univ.filter fun v => incident v e).card = 2)
    (few_low_degree :
      (univ.filter fun v =>
        ((univ.filter fun e => (1 / 4645327501 : ℝ) < δ e).filter
          (incident v)).card < 2).card ≤ 159)
    (hscale : ∀ e, c e = 2 * δ e / 27) :
    303 ≤ (univ.filter fun e => (2 / 125423842527 : ℝ) < c e).card := by
  classical
  have h := selected_edge_density incident
    (univ.filter fun e => (1 / 4645327501 : ℝ) < δ e) two_ends few_low_degree
  apply h.trans (card_le_card _)
  intro e he
  exact mem_filter.mpr ⟨mem_univ e, threshold_conversion (hscale e) (mem_filter.mp he).2⟩

end AME113Results.FourierRobustDensity
