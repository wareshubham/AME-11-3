import AME113Results.ParentPartialTrace
import AME113Results.ParentMarginalCoordinates
import AME113Results.WeylParseval

/-! Weyl Parseval on an arbitrary physical subsystem. -/

namespace AME113Results.ParentWeylPurity

open OpenQuantumProblem35 Finset AS ParentMarginalCoordinates
open scoped BigOperators Matrix

noncomputable section

variable {n : ℕ}

abbrev SubLabel (S : Finset (Fin n)) := S → Trit × Trit

def numberedSites (S : Finset (Fin n)) : Fin S.card ≃ S :=
  Fintype.equivOfCardEq (by simp)

def numberedConfig (S : Finset (Fin n)) : Config S.card 3 ≃ ConfigOn S 3 where
  toFun a i := a ((numberedSites S).symm i)
  invFun a i := a (numberedSites S i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

def numberedLabel (S : Finset (Fin n)) : PauliLabel S.card ≃ SubLabel S where
  toFun a i := a ((numberedSites S).symm i)
  invFun a i := a (numberedSites S i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

def subWeyl (ζ : ℂ) (S : Finset (Fin n)) (v : SubLabel S) :
    Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ :=
  fun a b => ∏ i : S, localWeyl ζ (v i) (a i) (b i)

theorem subWeyl_numbered (ζ : ℂ) (S : Finset (Fin n)) (v : PauliLabel S.card)
    (a b : Config S.card 3) :
    subWeyl ζ S (numberedLabel S v) (numberedConfig S a) (numberedConfig S b) =
      weylMatrix ζ v a b := by
  unfold subWeyl
  rw [← (numberedSites S).prod_comp]
  simp only [numberedLabel, numberedConfig, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rfl

theorem trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A B : Matrix κ κ ℂ) :
    Matrix.trace ((A.submatrix e e)ᴴ * B.submatrix e e) = Matrix.trace (Aᴴ * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply]
  calc
    _ = ∑ i : ι, ∑ j : κ, star (A j (e i)) * B j (e i) := by
      apply sum_congr rfl
      intro i _
      exact e.sum_comp (fun j : κ => star (A j (e i)) * B j (e i))
    _ = _ := e.sum_comp (fun i : κ => ∑ j : κ, star (A j i) * B j i)

theorem subWeyl_parseval {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (S : Finset (Fin n)) (M : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ) :
    (∑ u : SubLabel S, ‖Matrix.trace ((subWeyl ζ S u)ᴴ * M)‖ ^ 2) =
      (3 : ℝ) ^ S.card * ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  let e := numberedConfig S
  have h := weyl_parseval hζ (M.submatrix e e)
  have he (v : PauliLabel S.card) :
      weylMatrix ζ v = (subWeyl ζ S (numberedLabel S v)).submatrix e e := by
    ext a b
    exact (subWeyl_numbered ζ S v a b).symm
  simp_rw [he, trace_reindex] at h
  have hsum := (numberedLabel S).sum_comp
    (fun u : SubLabel S => ‖Matrix.trace ((subWeyl ζ S u)ᴴ * M)‖^2)
  rw [hsum] at h
  have hnorm : (∑ a : Config S.card 3, ∑ b : Config S.card 3,
      ‖M.submatrix e e a b‖^2) = ∑ a, ∑ b, ‖M a b‖^2 := by
    change (∑ a : Config S.card 3, ∑ b : Config S.card 3,
      ‖M (e a) (e b)‖^2) = _
    calc
      _ = ∑ a : Config S.card 3, ∑ b : ConfigOn S 3, ‖M (e a) b‖^2 := by
        apply sum_congr rfl
        intro a _
        exact e.sum_comp (fun b => ‖M (e a) b‖^2)
      _ = _ := e.sum_comp (fun a => ∑ b : ConfigOn S 3, ‖M a b‖^2)
  rw [hnorm] at h
  simpa only [card_config, Nat.cast_pow, Nat.cast_ofNat] using h

def extendLabel (S : Finset (Fin n)) (u : SubLabel S) : PauliLabel n :=
  fun i => if hi : i ∈ S then u ⟨i,hi⟩ else 0

@[simp] theorem extendLabel_mem (S : Finset (Fin n)) (u : SubLabel S) (i : S) :
    extendLabel S u i = u i := by simp [extendLabel, i.property]

@[simp] theorem extendLabel_notMem (S : Finset (Fin n)) (u : SubLabel S) {i : Fin n}
    (hi : i ∉ S) : extendLabel S u i = 0 := by simp [extendLabel, hi]

theorem weyl_extend_split (ζ : ℂ) (S : Finset (Fin n)) (u : SubLabel S)
    (a b : ConfigOn S 3) (z w : ConfigOn Sᶜ 3) :
    weylMatrix ζ (extendLabel S u) (splice S a z) (splice S b w) =
      if z = w then subWeyl ζ S u a b else 0 := by
  classical
  unfold weylMatrix
  rw [← prod_mul_prod_compl S]
  rw [← prod_coe_sort S, ← prod_coe_sort Sᶜ]
  simp only [extendLabel_mem, splice_mem, splice_compl]
  have hout (i : (Sᶜ : Finset (Fin n))) : extendLabel S u i = 0 :=
    extendLabel_notMem S u (mem_compl.mp i.property)
  simp_rw [hout, localWeyl_zero]
  by_cases hzw : z = w
  · simp [hzw, subWeyl]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hzw
    have hp : (∏ k : (Sᶜ : Finset (Fin n)), if z k = w k then (1 : ℂ) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (if_neg hi)
    rw [hp, mul_zero, if_neg hzw]

theorem weyl_extend_lift (ζ : ℂ) (S : Finset (Fin n)) (u : SubLabel S) :
    weylMatrix ζ (extendLabel S u) = liftLocal S (subWeyl ζ S u) := by
  ext x y
  obtain ⟨⟨a,z⟩,rfl⟩ := (AS.splitEquiv S).surjective x
  obtain ⟨⟨b,w⟩,rfl⟩ := (AS.splitEquiv S).surjective y
  exact (weyl_extend_split ζ S u a b z w).trans (liftLocal_apply_splice S _ a b z w).symm

theorem expectation_liftLocal (ψ : StateVector n 3) (S : Finset (Fin n))
    (A : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ) :
    expectation ψ (liftLocal S A) = Matrix.trace (A * reduced S ψ) := by
  classical
  unfold expectation
  rw [sum_split S]
  simp_rw [sum_split S (fun y => star (ψ _) * liftLocal S A _ y * ψ y)]
  simp only [liftLocal_apply_splice]
  calc
    _ = ∑ a : ConfigOn S 3, ∑ b : ConfigOn S 3, A a b *
        ∑ z : ConfigOn Sᶜ 3, ψ (splice S b z) * star (ψ (splice S a z)) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      rw [sum_eq_single z]
      · rw [if_pos rfl]
        ring
      · intro w _ hw
        rw [if_neg hw.symm, mul_zero, zero_mul]
      · simp
    _ = _ := rfl

theorem trace_adjoint_reduced (ψ : StateVector n 3) (S : Finset (Fin n))
    (A : Matrix (ConfigOn S 3) (ConfigOn S 3) ℂ) :
    Matrix.trace (Aᴴ * reduced S ψ) = star (Matrix.trace (A * reduced S ψ)) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    reduced_hermitian, Matrix.trace_mul_comm]

/-- The cumulative squared physical Weyl coefficients equal the actual
subsystem purity, with no maximal-mixing premise. -/
theorem physical_subsystem_parseval {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector n 3) (S : Finset (Fin n)) :
    (∑ u : SubLabel S, ‖expectation ψ (weylMatrix ζ (extendLabel S u))‖^2) =
      (3 : ℝ)^S.card * purity S ψ := by
  have h := subWeyl_parseval hζ S (reduced S ψ)
  simp_rw [trace_adjoint_reduced, norm_star] at h
  simp_rw [weyl_extend_lift, expectation_liftLocal]
  exact h

end

end AME113Results.ParentWeylPurity
