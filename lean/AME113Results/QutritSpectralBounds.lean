import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! Exact spectral estimates for the two leading directions of a trace-two contraction. -/

namespace AME113Results.QutritSpectralBounds

open Finset
open scoped BigOperators Matrix ComplexOrder

/-- A trace-two positive contraction has second eigenvalue at least one minus
its quadratic deficit. The proof only uses the largest two spectral entries. -/
theorem second_eigenvalue_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ev : ι → ℝ) (a b : ι) (hpos : ∀ i, 0 ≤ ev i) (hcap : ev a ≤ 1)
    (htop : ev b ≤ ev a) (hsecond : ∀ i, i ≠ a → ev i ≤ ev b)
    (htrace : ∑ i, ev i = 2) :
    1-(2-∑ i, (ev i)^2) ≤ ev b := by
  have hp (i : ι) : (ev i)^2 ≤ ev b*ev i + if i = a then (ev a)^2-ev b*ev a else 0 := by
    by_cases hi : i = a
    · subst i
      simp only [ite_true]
      linarith
    · simp only [if_neg hi, add_zero]
      have h := mul_le_mul_of_nonneg_right (hsecond i hi) (hpos i)
      nlinarith
  have hs := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hp i)
  simp only [sum_add_distrib, ← mul_sum, htrace, sum_ite_eq', mem_univ, if_true] at hs
  have hgap : 0 ≤ (1-ev a)*(ev a-ev b) :=
    mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr htop)
  nlinarith

/-- The top-two spectral plane dominates any unit direction in that plane by
the second eigenvalue; this is the exact two-dimensional quadratic identity. -/
theorem two_plane_quadratic_domination (l₀ l₁ a b u v : ℝ)
    (hpositive : 0 ≤ l₁) (horder : l₁ ≤ l₀) (hunit : a^2+b^2 = 1) :
    l₁*(a*u+b*v)^2 ≤ l₀*u^2+l₁*v^2 := by
  have hid : l₀*u^2+l₁*v^2-l₁*(a*u+b*v)^2 =
      (l₀-l₁)*u^2+l₁*(b*u-a*v)^2 := by
    nlinarith [congrArg (fun x : ℝ => l₁*u^2*x) hunit,
      congrArg (fun x : ℝ => l₁*v^2*x) hunit]
  have hnonneg : 0 ≤ (l₀-l₁)*u^2+l₁*(b*u-a*v)^2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr horder) (sq_nonneg _))
      (mul_nonneg hpositive (sq_nonneg _))
  linarith

noncomputable section

/-- Spectral cap from the actual positive complement, using the normalized eigenvector. -/
theorem eigenvalues_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.IsHermitian) (hcap : (1-R).PosSemidef) (i : ι) :
    hR.eigenvalues i ≤ 1 := by
  let u := hR.eigenvectorBasis i
  have hu : ‖u‖ = 1 := hR.eigenvectorBasis.orthonormal.1 i
  have hn : ∑ j, u j*u j = 1 := by
    have h : ‖u‖^2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    simpa only [pow_two] using h
  have hp := hcap.dotProduct_mulVec_nonneg (fun j => u j)
  have he := hR.mulVec_eigenvectorBasis i
  change R *ᵥ (fun j => u j) = hR.eigenvalues i • (fun j => u j) at he
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, he] at hp
  change 0 ≤ ∑ j, u j*(u j-hR.eigenvalues i*u j) at hp
  have hc : (∑ j, u j*(u j-hR.eigenvalues i*u j)) =
      (1-hR.eigenvalues i)*(∑ j, u j*u j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hc, hn, mul_one] at hp
  linarith

/-- Actual second spectral moment for an arbitrary real symmetric matrix. -/
theorem trace_square_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.IsHermitian) :
    Matrix.trace (R*R) = ∑ i, (hR.eigenvalues i)^2 := by
  have hpoly : R*R = (hR.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (fun i => (hR.eigenvalues i)^2) *
      (hR.eigenvectorUnitary : Matrix ι ι ℝ)ᴴ := by
    conv_lhs => rw [hR.spectral_theorem]
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, pow_two]
  rw [hpoly, Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]

/-- A concrete pair of leading spectral entries exists on every nontrivial
finite index type, with the exact deficit lower bound for the second entry. -/
theorem exists_two_leading {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (R : Matrix ι ι ℝ) (hR : R.PosSemidef) (hcap : (1-R).PosSemidef)
    (htrace : Matrix.trace R = 2) :
    ∃ a b : ι, a ≠ b ∧ hR.isHermitian.eigenvalues b ≤ hR.isHermitian.eigenvalues a ∧
      (∀ i, i ≠ a → hR.isHermitian.eigenvalues i ≤ hR.isHermitian.eigenvalues b) ∧
      1-(2-Matrix.trace (R*R)) ≤ hR.isHermitian.eigenvalues b := by
  let ev := hR.isHermitian.eigenvalues
  obtain ⟨a, -, ha⟩ := exists_max_image univ ev (by simp)
  have hn : (univ.erase a : Finset ι).Nonempty := by
    obtain ⟨b,hb⟩ := exists_ne a
    exact ⟨b, mem_erase.mpr ⟨hb, mem_univ b⟩⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image (univ.erase a) ev hn
  have hba : b ≠ a := (mem_erase.mp hb).1
  have htop : ev b ≤ ev a := ha b (mem_univ b)
  have hs : ∀ i, i ≠ a → ev i ≤ ev b :=
    fun i hi => hmax i (mem_erase.mpr ⟨hi, mem_univ i⟩)
  refine ⟨a,b,hba.symm,htop,hs,?_⟩
  have ht : ∑ i, ev i = 2 := by
    rw [hR.isHermitian.trace_eq_sum_eigenvalues] at htrace
    simpa [ev] using htrace
  have hl := second_eigenvalue_lower ev a b hR.eigenvalues_nonneg
    (eigenvalues_le_one R hR.isHermitian hcap a) htop hs ht
  simpa only [trace_square_eigenvalues R hR.isHermitian] using hl

end

end AME113Results.QutritSpectralBounds
