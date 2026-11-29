import AME113Results.LogicalLine
import AME113Results.QutritFourier
import AME113Results.RankNineBound

namespace AME113Results.LogicalLine

open Finset

private def rowOf (j : Cell) : Row := ⟨j.val / 3, by omega⟩

def otherLine (b : Fin 9) : Boundary := ⟨9 + b.val, by omega⟩

private theorem row_totals (a : Table) : ∑ r, rowSum a r = ∑ j, a j := by
  norm_num [rowSum, inRow, Fin.sum_univ_succ]
  ring

private theorem row_constant (k : Row → ℝ) (r : Row) :
    rowSum (fun j => k (rowOf j)) r = 3 * k r := by
  fin_cases r <;> norm_num [rowSum, inRow, rowOf, Fin.sum_univ_succ] <;> ring

private theorem line_transversal (k : Row → ℝ) (b : Fin 9) :
    boundarySum (fun j => k (rowOf j)) (otherLine b) = ∑ r, k r := by
  fin_cases b <;> norm_num [boundarySum, onBoundary, otherLine, rowOf, Fin.sum_univ_succ] <;> rfl

private theorem line_deviation_identity (a : Table) (h : ∑ j, a j = 1) :
    (∑ r, (rowSum a r - 1/3)^2) +
      (∑ b : Fin 9, (boundarySum a (otherLine b) - 1/3)^2) =
      3*(∑ j, a j^2) - 1/3 := by
  have he : (∑ r, (rowSum a r - 1/3)^2) +
      (∑ b : Fin 9, (boundarySum a (otherLine b) - 1/3)^2) =
      3*(∑ j, a j^2) + (∑ j, a j)^2 - (8/3)*(∑ j, a j) + 4/3 := by
    norm_num [rowSum, inRow, boundarySum, otherLine, onBoundary, Fin.sum_univ_succ]
    ring
  rw [he, h]
  ring

/-- Sum of the line-deviation weights over the three non-row directions.
The weights agree with the squared modulus of the nontrivial Fourier
coefficient when each three-outcome distribution is normalized. -/
noncomputable def nonRowWeight (a : Table) : ℝ :=
  (3/2) * ∑ b : Fin 9, (boundarySum a (otherLine b) - 1/3)^2

/-- A table with near-uniform rows and bounded non-row lines satisfies
the rescaled non-row weight bound used for the rank-nine sector gap. -/
theorem nonRowWeight_le (a : Table) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : ∀ j, 0 ≤ a j) (ht : ∑ j, a j = 1)
    (hr : ∀ r, |rowSum a r - 1/3| ≤ 2*ε/3)
    (hl : ∀ b : Boundary, 9 ≤ b.val → boundarySum a b ≤ 1/2 + ε) :
    nonRowWeight a ≤ (7/16) * (1+6*ε)^2 := by
  let k (r : Row) := (1/3 - rowSum a r) / 3 + 2*ε/3
  let m := 1 + 6*ε
  have hm : 0 < m := by dsimp [m]; linarith
  let c : Table := fun j => (a j + k (rowOf j)) / m
  have hk (r : Row) : 0 ≤ k r := by
    have hu := (abs_le.mp (hr r)).2
    dsimp [k]
    linarith
  have hc (j : Cell) : 0 ≤ c j := div_nonneg (add_nonneg (ha j) (hk _)) hm.le
  have hrow (r : Row) : rowSum c r = 1/3 := by
    have e : rowSum c r = (rowSum a r + rowSum (fun j => k (rowOf j)) r) / m := by
      have ev (j : Cell) :
          (if inRow r j then c j else 0) =
            ((if inRow r j then a j else 0) + (if inRow r j then k (rowOf j) else 0))/m := by
        split <;> simp_all [c]
      simp only [rowSum, ev, ← sum_div, sum_add_distrib]
    rw [e, row_constant]
    apply (div_eq_iff hm.ne').mpr
    dsimp [k, m]
    ring
  have hksum : ∑ r, k r = 2*ε := by
    change ∑ r : Row, ((1/3 - rowSum a r)/3 + 2*ε/3) = 2*ε
    simp only [sum_add_distrib, ← sum_div, sum_sub_distrib, row_totals, ht, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hline (b : Fin 9) :
      boundarySum c (otherLine b) = (boundarySum a (otherLine b) + 2*ε) / m := by
    have ev (j : Cell) :
        (if onBoundary (otherLine b) j then c j else 0) =
          ((if onBoundary (otherLine b) j then a j else 0) +
            (if onBoundary (otherLine b) j then k (rowOf j) else 0))/m := by
      split <;> simp_all [c]
    change (∑ j, if onBoundary (otherLine b) j then c j else 0) = _
    simp only [ev, ← sum_div, sum_add_distrib]
    change (boundarySum a (otherLine b) + boundarySum (fun j => k (rowOf j)) (otherLine b)) / m = _
    rw [line_transversal, hksum]
  have hcBound (b : Boundary) (hb : 9 ≤ b.val) : boundarySum c b ≤ 1/2 := by
    let b' : Fin 9 := ⟨b.val - 9, by omega⟩
    have he : otherLine b' = b := by apply Fin.ext; dsimp [otherLine, b']; omega
    rw [← he, hline]
    apply (div_le_iff₀ hm).mpr
    rw [he]
    dsimp [m]
    linarith [hl b hb]
  have hct : ∑ j, c j = 1 := by rw [← row_totals, show (∑ r, rowSum c r) = 1 by
    simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num]
  have hmain := purity_le c hc hrow hcBound
  have hidentity := line_deviation_identity c hct
  simp only [hrow, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero, zero_add] at hidentity
  have hbound : nonRowWeight c ≤ 7/16 := by
    show (3/2) * _ ≤ 7/16
    linarith
  have hratio (b : Fin 9) : boundarySum a (otherLine b) - 1/3 =
      m * (boundarySum c (otherLine b) - 1/3) := by
    rw [hline]
    field_simp
    dsimp [m]
    ring
  have hscale : nonRowWeight a = m^2 * nonRowWeight c := by
    unfold nonRowWeight
    simp_rw [hratio, mul_pow, ← mul_sum]
    ring
  rw [hscale]
  exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg m)).trans_eq (mul_comm _ _)

/-- The mass of an outcome of one of the three non-row affine directions. -/
def lineMass (a : Table) (s k : Fin 3) : ℝ :=
  boundarySum a (otherLine ⟨3*s.val+k.val, by omega⟩)

theorem nonRowWeight_eq_fourier (a : Table) (ht : ∑ j, a j = 1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) :
    nonRowWeight a =
      ∑ s : Fin 3, ‖ternaryFourier ζ (lineMass a s 0) (lineMass a s 1) (lineMass a s 2)‖^2 := by
  have hnorm (s : Fin 3) : lineMass a s 0 + lineMass a s 1 + lineMass a s 2 = 1 := by
    fin_cases s <;>
      norm_num [lineMass, boundarySum, onBoundary, otherLine, Fin.sum_univ_succ] at ht ⊢ <;>
      linarith
  simp_rw [ternaryFourier_normalized_weight hζ _ _ _ (hnorm _)]
  norm_num [nonRowWeight, lineMass, otherLine, Fin.sum_univ_succ, Fin.val_succ]
  ring

/-- The converse triangle inequality for conditioned single-qutrit data. -/
theorem conditional_mass_le_of_sum_norm {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    (w : I → E) (ε : ℝ) (ht : ∑ j, ‖w j‖ = 1)
    (hsmall : ‖∑ j, w j‖ ≤ 2*ε) (j : I) : ‖w j‖ ≤ 1/2+ε := by
  classical
  let s := (univ : Finset I).erase j
  have hj : j ∈ (univ : Finset I) := mem_univ j
  have hpart : (∑ i ∈ s, w i) + w j = ∑ i, w i := sum_erase_add _ _ hj
  have hcut : w j = (∑ i, w i) - ∑ i ∈ s, w i := by
    rw [← hpart, add_comm, add_sub_cancel_right]
  have hnorm : ‖∑ i ∈ s, w i‖ ≤ ∑ i ∈ s, ‖w i‖ := norm_sum_le s w
  have hbound : ‖w j‖ ≤ 2*ε + ∑ i ∈ s, ‖w i‖ := by
    rw [hcut]
    exact (norm_sub_le _ _).trans (add_le_add hsmall hnorm)
  have hsum : (∑ i ∈ s, ‖w i‖) + ‖w j‖ = 1 := (sum_erase_add _ _ hj).trans ht
  linarith

theorem conditional_mass_le_of_norm_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Fin 3 → E)
    (q : Fin 3 → ℝ) (ε : ℝ)
    (hq : ∀ j, 0 ≤ q j) (ht : ∑ j, q j = 1) (hu : ∀ j, ‖u j‖ = 1)
    (hsmall : ‖∑ j, q j • u j‖ ≤ 2*ε) (j : Fin 3) :
    q j ≤ 1/2+ε := by
  have hnorm (i : Fin 3) : ‖q i • u i‖ = q i := by
    rw [norm_smul, Real.norm_of_nonneg (hq i), hu, mul_one]
  have h := conditional_mass_le_of_sum_norm (fun i => q i • u i) ε
    (by simpa only [hnorm] using ht) hsmall j
  simpa only [hnorm] using h

end AME113Results.LogicalLine
