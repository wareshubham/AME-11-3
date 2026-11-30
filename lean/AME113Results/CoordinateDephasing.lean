import AME113Results.ChoiDephasingLoss

/-! Entrywise orthogonal dephasing, exact purity loss, and coordinate subadditivity. -/

namespace AME113Results.CoordinateDephasing

open Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def frobeniusSquared (A : Matrix ι κ ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖^2

theorem trace_adjoint_eq_frobenius (A : Matrix ι κ ℂ) :
    (Matrix.trace (Aᴴ*A)).re = frobeniusSquared A := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,frobeniusSquared]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change ((starRingEnd ℂ) (A i j)*A i j).re = ‖A i j‖^2
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

def diagonalBlock (P : Matrix (ι × κ) (ι × κ) ℂ) (x : ι) : Matrix κ κ ℂ :=
  P.submatrix (fun a => (x,a)) (fun a => (x,a))

def blockLoss (P : Matrix (ι × κ) (ι × κ) ℂ) : ℝ := by
  classical
  exact ∑ x, ∑ y, ∑ a, ∑ b, if x = y then 0 else ‖P (x,a) (y,b)‖^2

omit [Fintype ι] [Fintype κ] in
theorem diagonalBlock_hermitian (P : Matrix (ι × κ) (ι × κ) ℂ) (hP : P.IsHermitian)
    (x : ι) : (diagonalBlock P x).IsHermitian := hP.submatrix _

omit [Fintype ι] [Fintype κ] in
theorem diagonalBlock_positive (P : Matrix (ι × κ) (ι × κ) ℂ) (hP : P.PosSemidef)
    (x : ι) : (diagonalBlock P x).PosSemidef := hP.submatrix _

theorem frobenius_split_blocks (P : Matrix (ι × κ) (ι × κ) ℂ) :
    frobeniusSquared P = (∑ x, frobeniusSquared (diagonalBlock P x))+blockLoss P := by
  classical
  have he : frobeniusSquared P = ∑ x, ∑ y, ∑ a, ∑ b, ‖P (x,a) (y,b)‖^2 := by
    simp only [frobeniusSquared,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  have hd : (∑ x, frobeniusSquared (diagonalBlock P x)) =
      ∑ x, ∑ y, ∑ a, ∑ b, if x = y then ‖P (x,a) (y,b)‖^2 else 0 := by
    simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq,mem_univ,if_true]
    rfl
  rw [he,hd,blockLoss,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases hxy : x = y <;> simp [hxy]

/-- For an actual projection with trace-one diagonal blocks, the total block
purity deficit is exactly its squared dephasing loss. -/
theorem projection_block_deficit (P : Matrix (ι × κ) (ι × κ) ℂ)
    (hP : P.IsHermitian) (hPP : P*P = P)
    (ht : ∀ x, Matrix.trace (diagonalBlock P x) = 1) :
    (∑ x, (1-(Matrix.trace (diagonalBlock P x*diagonalBlock P x)).re)) = blockLoss P := by
  have htr : Matrix.trace P = Fintype.card ι := by
    calc
      _ = ∑ x, Matrix.trace (diagonalBlock P x) := by
        simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,diagonalBlock,Matrix.submatrix_apply]
      _ = _ := by simp [ht]
  have hnorm : frobeniusSquared P = (Fintype.card ι : ℝ) := by
    rw [← trace_adjoint_eq_frobenius,hP.eq,hPP,htr]
    simp
  have hb (x : ι) : (Matrix.trace (diagonalBlock P x*diagonalBlock P x)).re =
      frobeniusSquared (diagonalBlock P x) := by
    have h := trace_adjoint_eq_frobenius (diagonalBlock P x)
    rw [(diagonalBlock_hermitian P hP x).eq] at h
    exact h
  simp_rw [hb]
  rw [sum_sub_distrib]
  have he := frobenius_split_blocks P
  rw [hnorm] at he
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith

variable {I : Type*} [Fintype I] [Fintype (I → Fin 3)]

def coordinateLoss (P : Matrix ((I → Fin 3) × κ) ((I → Fin 3) × κ) ℂ) (i : I) : ℝ := by
  classical
  exact ∑ x, ∑ y, ∑ a, ∑ b, if x i = y i then 0 else ‖P (x,a) (y,b)‖^2

/-- Loss under all coordinate dephasings is at most the sum of the individual
losses. This is proved directly on the actual matrix entries. -/
theorem blockLoss_le_sum_coordinateLoss
    (P : Matrix ((I → Fin 3) × κ) ((I → Fin 3) × κ) ℂ) :
    blockLoss P ≤ ∑ i : I, coordinateLoss (I := I) P i := by
  classical
  let : DecidableEq (I → Fin 3) := Classical.decEq _
  have he (x y : I → Fin 3) (a b : κ) :
      (if x = y then 0 else ‖P (x,a) (y,b)‖^2) ≤
        ∑ i, if x i = y i then 0 else ‖P (x,a) (y,b)‖^2 := by
    by_cases hxy : x = y
    · simp [hxy]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
      rw [if_neg hxy]
      have h := single_le_sum (s := (univ : Finset I))
        (f := fun j => if x j = y j then 0 else ‖P (x,a) (y,b)‖^2)
        (fun j _ => by split_ifs <;> positivity) (mem_univ i)
      simpa only [if_neg hi] using h
  have h := sum_le_sum (s := (univ : Finset (I → Fin 3))) fun x _ =>
    sum_le_sum (s := (univ : Finset (I → Fin 3))) fun y _ =>
      sum_le_sum (s := (univ : Finset κ)) fun a _ =>
        sum_le_sum (s := (univ : Finset κ)) fun b _ => he x y a b
  calc
    blockLoss P ≤ ∑ x, ∑ y, ∑ a, ∑ b, ∑ i,
      if x i = y i then 0 else ‖P (x,a) (y,b)‖^2 := by
        simpa only [blockLoss] using h
    _ = _ := by
      simp only [coordinateLoss]
      conv_lhs =>
        arg 2
        intro x
        arg 2
        intro y
        arg 2
        intro a
        rw [sum_comm]
      conv_lhs =>
        arg 2
        intro x
        arg 2
        intro y
        rw [sum_comm]
      conv_lhs =>
        arg 2
        intro x
        rw [sum_comm]
      rw [sum_comm]

end
end AME113Results.CoordinateDephasing
