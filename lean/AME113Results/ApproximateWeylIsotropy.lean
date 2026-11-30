import AME113Results.ApproximateProductParity
import AME113Results.DiagonalTernaryParity

/-! Small actual state errors force the rounded ternary Weyl labels to commute. -/

namespace AME113Results.ApproximateWeylIsotropy

open OpenQuantumProblem35 ProductUnitaryAlgebra ApproximateProductParity
open DiagonalTernaryParity
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def phasedUnitary {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) (u : PauliLabel n) :
    Matrix.unitaryGroup (Config n 3) ℂ :=
  scalarUnitary hζ c *
    ⟨weylMatrix ζ u,Matrix.mem_unitaryGroup_iff'.mpr (weyl_conjTranspose_mul_self hζ u)⟩

theorem phasedUnitary_coe {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) (u : PauliLabel n) :
    (phasedUnitary hζ c u : Matrix (Config n 3) (Config n 3) ℂ) =
      ternaryCharacter ζ c • weylMatrix ζ u := by
  change (ternaryCharacter ζ c • (1 : Matrix (Config n 3) (Config n 3) ℂ))*_ = _
  rw [Matrix.smul_mul,Matrix.one_mul]

theorem phased_commutation {ζ : ℂ} (hζ : ζ^3 = 1) (c d : Trit) (u v : PauliLabel n) :
    (phasedUnitary hζ c u : Matrix (Config n 3) (Config n 3) ℂ)*
      (phasedUnitary hζ d v : Matrix (Config n 3) (Config n 3) ℂ) =
      ternaryCharacter ζ (-commutation u v) •
        ((phasedUnitary hζ d v : Matrix (Config n 3) (Config n 3) ℂ)*
          (phasedUnitary hζ c u : Matrix (Config n 3) (Config n 3) ℂ)) := by
  simp only [phasedUnitary_coe,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [weyl_commutation hζ u v]
  simp only [smul_smul]
  congr 1
  ring

/-- Noncommuting Weyl operators are separated by the exact cube-root gap,
so sufficiently accurate approximate stabilizers must commute exactly. -/
theorem commutation_zero_of_errors {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (ψ : StateVector n 3) (hψ : ‖ψ‖ = 1) (c d : Trit) (u v : PauliLabel n)
    (ξ : ℝ) (hξ : 0 ≤ ξ) (hgap : 16*ξ^2 < 3)
    (hu : stateError (phasedUnitary hζ.pow_eq_one c u) ψ ≤ ξ)
    (hv : stateError (phasedUnitary hζ.pow_eq_one d v) ψ ≤ ξ) :
    commutation u v = 0 := by
  let U := phasedUnitary hζ.pow_eq_one c u
  let V := phasedUnitary hζ.pow_eq_one d v
  have hprod : stateError (U*V) ψ ≤ 2*ξ := by
    have hh := stateError_mul U V ψ
    dsimp only [U,V] at hh
    linarith
  have hprod' : stateError (V*U) ψ ≤ 2*ξ := by
    have hh := stateError_mul V U ψ
    dsimp only [U,V] at hh
    linarith
  have hdist : ‖matrixAct (U*V : Matrix.unitaryGroup (Config n 3) ℂ) ψ-
      matrixAct (V*U : Matrix.unitaryGroup (Config n 3) ℂ) ψ‖ ≤ 4*ξ := by
    have hh := norm_sub_le_norm_sub_add_norm_sub (matrixAct (U*V : Matrix.unitaryGroup (Config n 3) ℂ) ψ) ψ
      (matrixAct (V*U : Matrix.unitaryGroup (Config n 3) ℂ) ψ)
    rw [norm_sub_rev ψ] at hh
    change _ ≤ stateError (U*V) ψ+stateError (V*U) ψ at hh
    linarith
  have hscalar : matrixAct (U*V : Matrix.unitaryGroup (Config n 3) ℂ) ψ =
      ternaryCharacter ζ (-commutation u v) •
        matrixAct (V*U : Matrix.unitaryGroup (Config n 3) ℂ) ψ := by
    change matrixAct ((U : Matrix (Config n 3) (Config n 3) ℂ)*
      (V : Matrix (Config n 3) (Config n 3) ℂ)) ψ = _
    rw [show (U : Matrix (Config n 3) (Config n 3) ℂ)*
        (V : Matrix (Config n 3) (Config n 3) ℂ) =
        ternaryCharacter ζ (-commutation u v) •
          ((V : Matrix (Config n 3) (Config n 3) ℂ)*(U : Matrix (Config n 3) (Config n 3) ℂ))
        from phased_commutation hζ.pow_eq_one c d u v,matrixAct_matrix_smul]
    rfl
  rw [hscalar] at hdist
  have hsub : ternaryCharacter ζ (-commutation u v) •
      matrixAct (V*U : Matrix.unitaryGroup (Config n 3) ℂ) ψ-
        matrixAct (V*U : Matrix.unitaryGroup (Config n 3) ℂ) ψ =
      (ternaryCharacter ζ (-commutation u v)-1) •
        matrixAct (V*U : Matrix.unitaryGroup (Config n 3) ℂ) ψ := by
    rw [sub_smul,one_smul]
  rw [hsub,norm_smul,
    matrixAct_norm_of_unitary _ (Unitary.coe_star_mul_self (V*U)),hψ,mul_one] at hdist
  by_contra hne
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤4) hξ)).mpr hdist
  rw [character_distance_sq hζ,if_neg (neg_ne_zero.mpr hne)] at hs
  nlinarith

/-- Isotropy extends from the selected physical generators to their full
ternary linear span. -/
theorem span_isotropic {ι : Type*} (w : ι → PauliLabel n)
    (h : ∀ i j, commutation (w i) (w j) = 0) :
    IsIsotropic (Submodule.span Trit (Set.range w)) := by
  intro u hu v hv
  change pauliForm n u v = 0
  have hright (i : ι) : ∀ v ∈ Submodule.span Trit (Set.range w), pauliForm n (w i) v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨j,rfl⟩ := hv; exact h i j
    | zero => simp
    | add x y _ _ hx hy => simp [map_add,hx,hy]
    | smul a x _ hx => simp [map_smul,hx]
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨i,rfl⟩ := hu; exact hright i v hv
  | zero => simp
  | add x y _ _ hx hy => simp [map_add,hx,hy]
  | smul a x _ hx => simp [map_smul,hx]

theorem span_rank_le {ι : Type*} (w : ι → PauliLabel n)
    (h : IsIsotropic (Submodule.span Trit (Set.range w))) :
    Module.finrank Trit (Submodule.span Trit (Set.range w)) ≤ n := by
  have hh := Submodule.finrank_mono (le_pauliCentralizer h)
  rw [finrank_pauliCentralizer] at hh
  omega

end
end AME113Results.ApproximateWeylIsotropy
