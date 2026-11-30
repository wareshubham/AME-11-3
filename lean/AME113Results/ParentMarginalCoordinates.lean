import AME113Results.ParentHamiltonianPhysical
import AME113Results.ASPartialTrace

/-!
# Coordinate-independent parent marginals

The ordered five/six Schmidt construction is identified here with the actual
partial trace on a subset of physical sites.  Consequently later overlap
identities can use arbitrary-subsystem coordinates without changing which
parent projections are being studied.
-/

namespace AME113Results.ParentMarginalCoordinates

open OpenQuantumProblem35 ParentHamiltonianPhysical SixSiteCuts Finset
open scoped BigOperators Matrix

noncomputable section

theorem mem_cut_iff_last (D : Cut) (i : Fin 11) :
    i ∈ D.val ↔ 5 ≤ (cutPermutation D i).val := by
  have h := cutPermutation_spec D i
  constructor
  · intro hi
    by_contra hn
    exact (h.mp (Nat.lt_of_not_ge hn)) hi
  · intro hi
    by_contra hn
    exact not_lt_of_ge hi (h.mpr hn)

def lastSiteEquiv (D : Cut) : Fin 6 ≃ D.val where
  toFun j := ⟨(cutPermutation D).symm (rightIndex (by norm_num : 5 ≤ 11) j), by
    apply (mem_cut_iff_last D _).mpr
    simp [rightIndex]⟩
  invFun i := ⟨(cutPermutation D i.val).val - 5, by
    have h := (mem_cut_iff_last D i.val).mp i.property
    have hlt := (cutPermutation D i.val).isLt
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp [rightIndex]
  right_inv i := by
    apply Subtype.ext
    apply (cutPermutation D).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, rightIndex]
    have h := (mem_cut_iff_last D i.val).mp i.property
    omega

def firstSiteEquiv (D : Cut) : Fin 5 ≃ (D.valᶜ : Finset (Fin 11)) where
  toFun j := ⟨(cutPermutation D).symm (leftIndex (by norm_num : 5 ≤ 11) j), by
    apply mem_compl.mpr
    apply (cutPermutation_spec D _).mp
    simp [leftIndex]⟩
  invFun i := ⟨(cutPermutation D i.val).val, by
    exact (cutPermutation_spec D i.val).mpr (mem_compl.mp i.property)⟩
  left_inv j := by
    apply Fin.ext
    simp [leftIndex]
  right_inv i := by
    apply Subtype.ext
    apply (cutPermutation D).injective
    apply Fin.ext
    simp [leftIndex]

def lastConfigEquiv (D : Cut) : Config 6 3 ≃ AS.ConfigOn D.val 3 where
  toFun b i := b ((lastSiteEquiv D).symm i)
  invFun b j := b (lastSiteEquiv D j)
  left_inv b := by funext j; simp
  right_inv b := by funext j; simp

def firstConfigEquiv (D : Cut) : Config 5 3 ≃ AS.ConfigOn D.valᶜ 3 where
  toFun a i := a ((firstSiteEquiv D).symm i)
  invFun a j := a (firstSiteEquiv D j)
  left_inv a := by funext j; simp
  right_inv a := by funext j; simp

theorem split_eq_splice (D : Cut) (a : Config 5 3) (b : Config 6 3) :
    AME113.splitEquiv (cutPermutation D) (a,b) =
      AS.splice D.val (lastConfigEquiv D b) (firstConfigEquiv D a) := by
  funext i
  change (if hi : (cutPermutation D i).val < 5 then
      a ⟨(cutPermutation D i).val, hi⟩ else
      b ⟨(cutPermutation D i).val-5, by omega⟩) = _
  by_cases hi : i ∈ D.val
  · have hn : ¬ (cutPermutation D i).val < 5 :=
      not_lt_of_ge ((mem_cut_iff_last D i).mp hi)
    simp only [dif_neg hn, AS.splice, dif_pos hi]
    rfl
  · have hn : (cutPermutation D i).val < 5 := (cutPermutation_spec D i).mpr hi
    simp only [dif_pos hn, AS.splice, dif_neg hi]
    rfl

/-- The Schmidt-matrix marginal is the physical partial trace, up to its
explicit coordinate equivalence. -/
theorem sixMarginal_eq_reduced (ψ : StateVector 11 3) (D : Cut)
    (b c : Config 6 3) :
    sixMarginal ψ (cutPermutation D) b c =
      AS.reduced D.val ψ (lastConfigEquiv D b) (lastConfigEquiv D c) := by
  rw [sixMarginal_apply]
  simp_rw [split_eq_splice]
  exact (firstConfigEquiv D).sum_comp
    (fun z => ψ (AS.splice D.val (lastConfigEquiv D b) z) *
      star (ψ (AS.splice D.val (lastConfigEquiv D c) z)))

variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}

/-- Tensor a matrix on an arbitrary subset with identity on its complement. -/
def liftLocal (S : Finset I) (A : Matrix (AS.ConfigOn S d) (AS.ConfigOn S d) ℂ) :
    Matrix (I → Fin d) (I → Fin d) ℂ :=
  fun x y => if (fun i : (Sᶜ : Finset I) => x i) = (fun i : (Sᶜ : Finset I) => y i)
    then A (fun i : S => x i) (fun i : S => y i) else 0

theorem liftLocal_apply_splice (S : Finset I)
    (A : Matrix (AS.ConfigOn S d) (AS.ConfigOn S d) ℂ)
    (a b : AS.ConfigOn S d) (u v : AS.ConfigOn Sᶜ d) :
    liftLocal S A (AS.splice S a u) (AS.splice S b v) =
      if u = v then A a b else 0 := by
  simp [liftLocal]

def liftReduced (S : Finset I) (ψ : (I → Fin d) → ℂ) :
    Matrix (I → Fin d) (I → Fin d) ℂ := liftLocal S (AS.reduced S ψ)

/-- The parent matrix used throughout the physical theorems is literally the
scaled, lifted partial trace on its six-site subset. -/
theorem parentProjector_eq_liftReduced (ψ : StateVector 11 3) (D : Cut) :
    parentProjector ψ D = (243 : ℂ) • liftReduced D.val ψ := by
  ext x y
  obtain ⟨⟨a,b⟩, rfl⟩ := (AME113.splitEquiv (cutPermutation D)).surjective x
  obtain ⟨⟨c,e⟩, rfl⟩ := (AME113.splitEquiv (cutPermutation D)).surjective y
  rw [parentProjector, liftSix_apply_split]
  simp only [sixSupport, Matrix.smul_apply, smul_eq_mul, sixMarginal_eq_reduced]
  rw [split_eq_splice, split_eq_splice, liftReduced, liftLocal_apply_splice]
  by_cases h : a = c <;> simp [h]

end
end AME113Results.ParentMarginalCoordinates
