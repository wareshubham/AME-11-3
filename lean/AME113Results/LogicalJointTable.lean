import AME113Results.LogicalLineRescaling
import AME113Results.SymmetricWeyl

namespace AME113Results.LogicalLine

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix

private theorem sum_trit {R : Type*} [AddCommMonoid R] (f : Trit → R) :
    (∑ j, f j) = f 0 + (f 1 + f 2) := by
  rw [show (univ : Finset Trit) = {0,1,2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_singleton]

def jointTable (p : Trit → Trit → ℝ) : Table := fun j => p ((j.val / 3 : ℕ) : Trit) ((j.val % 3 : ℕ) : Trit)

def lineDistribution (p : Trit → Trit → ℝ) (s t : Trit) : ℝ := ∑ j : Trit, p j (s*j+t)

theorem jointTable_rowSum (p : Trit → Trit → ℝ) (j : Row) :
    rowSum (jointTable p) j = ∑ k : Trit, p (j.val : Trit) k := by
  fin_cases j <;> norm_num [rowSum, inRow, jointTable, Fin.sum_univ_succ, sum_trit] <;> rfl

theorem sum_jointTable (p : Trit → Trit → ℝ) :
    ∑ x, jointTable p x = ∑ j : Trit, ∑ k : Trit, p j k := by
  norm_num [jointTable, Fin.sum_univ_succ, sum_trit]
  simp only [show (3 : Trit) = 0 by decide, show (4 : Trit) = 1 by decide,
    show (5 : Trit) = 2 by decide, show (6 : Trit) = 0 by decide,
    show (7 : Trit) = 1 by decide, show (8 : Trit) = 2 by decide]
  ring

theorem jointTable_lineMass (p : Trit → Trit → ℝ) (s t : Fin 3) :
    lineMass (jointTable p) s t = lineDistribution p (s.val : Trit) (t.val : Trit) := by
  fin_cases s <;> fin_cases t <;>
    norm_num [lineMass, otherLine, boundarySum, onBoundary, jointTable, lineDistribution,
      Fin.sum_univ_succ, sum_trit] <;> rfl

theorem jointTable_boundarySum (p : Trit → Trit → ℝ) (b : Boundary) (hb : 9 ≤ b.val) :
    ∃ s t : Trit, boundarySum (jointTable p) b = lineDistribution p s t := by
  let s : Fin 3 := ⟨(b.val - 9) / 3, by omega⟩
  let t : Fin 3 := ⟨(b.val - 9) % 3, by omega⟩
  refine ⟨s.val, t.val, ?_⟩
  rw [← jointTable_lineMass p s t]
  congr 1
  apply Fin.ext
  change b.val = 9+(3*s.val+t.val)
  dsimp [s,t]
  omega

theorem sum_lineDistribution (p : Trit → Trit → ℝ) (s : Trit) :
    ∑ t : Trit, lineDistribution p s t = ∑ j : Trit, ∑ k : Trit, p j k := by
  unfold lineDistribution
  rw [sum_comm]
  exact sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addLeft (s*j)) (p j)

theorem lineDistribution_fourier {ζ : ℂ} (hζ : ζ^3 = 1) (p : Trit → Trit → ℝ) (s : Trit) :
    (∑ t : Trit, ternaryCharacter ζ t * (lineDistribution p s t : ℂ)) =
      ∑ j : Trit, ∑ k : Trit, (ternaryCharacter ζ j ^ (-s).val * ternaryCharacter ζ k) * (p j k : ℂ) := by
  simp only [lineDistribution, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ k : Trit, ternaryCharacter ζ (k-s*j) * (p j k : ℂ) := by
      have h := Equiv.sum_comp (Equiv.addLeft (s*j))
        (fun k => ternaryCharacter ζ (k-s*j) * (p j k : ℂ))
      change (∑ t : Trit, ternaryCharacter ζ (s*j+t-s*j) * (p j (s*j+t) : ℂ)) = _ at h
      simpa only [add_sub_cancel_left] using h
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [ternaryCharacter_pow hζ, ZMod.natCast_zmod_val, neg_mul, ← ternaryCharacter_add hζ]
      congr 2
      abel

/-- The joint distribution of two commuting order-three projectors. -/
noncomputable def commutingOutcomeMass {n : ℕ} (ζ : ℂ)
    (U V : Matrix (Config n 3) (Config n 3) ℂ) (φ : StateVector n 3) (j k : Trit) : ℝ :=
  ternaryOutcomeMass ζ V (matrixAct (ternaryProjector ζ U j) φ) k

theorem sum_commutingOutcomeMass_row {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U V : Matrix (Config n 3) (Config n 3) ℂ) (hV : V^3 = 1) (hunitV : Vᴴ*V = 1)
    (φ : StateVector n 3) (j : Trit) :
    (∑ k, commutingOutcomeMass ζ U V φ j k) = ternaryOutcomeMass ζ U φ j :=
  sum_ternaryOutcomeMass hζ V hV hunitV _

theorem lineDistribution_of_commutingOutcomeMass {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (U V W : Matrix (Config n 3) (Config n 3) ℂ) (hU : U^3 = 1) (hV : V^3 = 1) (hW : W^3 = 1)
    (hunitU : Uᴴ*U = 1) (hunitV : Vᴴ*V = 1) (hunitW : Wᴴ*W = 1) (hc : Commute U V)
    (φ : StateVector n 3) (s : Trit) (hw : W = U^(-s).val*V) :
    lineDistribution (commutingOutcomeMass ζ U V φ) s = ternaryOutcomeMass ζ W φ := by
  apply ternary_mass_eq_of_fourier hζ
  · rw [sum_lineDistribution, sum_ternaryOutcomeMass hζ W hW hunitW]
    simp_rw [sum_commutingOutcomeMass_row hζ U V hV hunitV,
      sum_ternaryOutcomeMass hζ U hU hunitU]
  · rw [lineDistribution_fourier hζ.pow_eq_one]
    have h := ternaryOutcomeMass_fourier hζ W hW hunitW φ 1
    simp only [pow_one] at h
    rw [h, hw, ← pow_one V, expectation_commuting_masses hζ U V hU hV hunitU hunitV hc]
    simp only [pow_one, commutingOutcomeMass, ternaryOutcomeMass, Complex.ofReal_pow]

end AME113Results.LogicalLine
