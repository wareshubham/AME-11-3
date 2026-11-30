import AME113Results.ParentBlockBasis
import AME113Results.ParentWeylPurity
import AME113Results.ProductUnitaryAlgebra
import AME113Results.QutritFrobenius

/-! Actual small-support tensor expectations and local normalized traces in an AME state. -/

namespace AME113Results.ProductLocalFlatness

open OpenQuantumProblem35 Finset ParentProductMarginals ParentBlockBasis
open ParentMarginalCoordinates ParentWeylPurity ProductUnitaryAlgebra QutritRayGeometry
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem productMatrix_lift (S : Finset (Fin 11)) (T : Fin 11 → AME113Results.QutritMatrix)
    (hout : ∀ i, i ∉ S → T i = 1) :
    productMatrix T = liftLocal S (subProductMatrix S T) := by
  have hc : subProductMatrix Sᶜ T = 1 :=
    subProductMatrix_eq_one _ _ (fun i hi => hout i (mem_compl.mp hi))
  ext x y
  obtain ⟨⟨a,z⟩,rfl⟩ := (AS.splitEquiv S).surjective x
  obtain ⟨⟨b,w⟩,rfl⟩ := (AS.splitEquiv S).surjective y
  change productMatrix T (AS.splice S a z) (AS.splice S b w) =
    liftLocal S (subProductMatrix S T) (AS.splice S a z) (AS.splice S b w)
  rw [productMatrix_split,hc,Matrix.one_apply,liftLocal_apply_splice]
  split_ifs <;> simp

theorem trace_subProductMatrix (S : Finset (Fin 11)) (T : Fin 11 → AME113Results.QutritMatrix) :
    Matrix.trace (subProductMatrix S T) = ∏ i : S, Matrix.trace (T i) := by
  change (∑ x : S → Fin 3, ∏ i : S, T i (x i) (x i)) = ∏ i : S, ∑ a : Fin 3, T i a a
  exact (Fintype.prod_sum (fun i : S => fun a : Fin 3 => T i a a)).symm

def localTrace (A : AME113Results.QutritMatrix) : ℂ := (1/3 : ℂ)*Matrix.trace A

/-- Flat physical marginals make a supported tensor observable's expectation
exactly the product of its normalized local traces. -/
theorem ame_product_expectation {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 11)) (hS : S.card ≤ 5) (T : Fin 11 → AME113Results.QutritMatrix)
    (hout : ∀ i, i ∉ S → T i = 1) :
    expectation ψ (productMatrix T) = ∏ i : S, localTrace (T i) := by
  rw [productMatrix_lift S T hout,expectation_liftLocal,AS.ame_reduced hψ S hS,
    Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,trace_subProductMatrix]
  simp only [localTrace,prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,smul_eq_mul]

theorem localTrace_norm_le_one (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    ‖localTrace (U : AME113Results.QutritMatrix)‖ ≤ 1 := by
  have hentry (i : Fin 3) : ‖(U : AME113Results.QutritMatrix) i i‖ ≤ 1 := by
    exact (entry_norm_le _ i i).trans_eq (CStarRing.norm_coe_unitary U)
  have ht : ‖Matrix.trace (U : AME113Results.QutritMatrix)‖ ≤ 3 := by
    calc
      _ ≤ ∑ i : Fin 3, ‖(U : AME113Results.QutritMatrix) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, (1 : ℝ) := sum_le_sum fun i _ => hentry i
      _ = _ := by simp
  rw [localTrace,norm_mul]
  norm_num
  linarith

/-- For a normalized physical state, vector error determines the real part
of the actual unitary expectation exactly. -/
theorem stateError_squared (U : Matrix.unitaryGroup (Config 11 3) ℂ)
    (ψ : StateVector 11 3) (hψ : ‖ψ‖ = 1) :
    stateError U ψ^2 = 2-2*(expectation ψ U).re := by
  have hU : (U : Matrix (Config 11 3) (Config 11 3) ℂ)ᴴ*
      (U : Matrix (Config 11 3) (Config 11 3) ℂ) = 1 := Unitary.coe_star_mul_self U
  have hc : ⟪matrixAct (U : Matrix (Config 11 3) (Config 11 3) ℂ) ψ,ψ⟫_ℂ =
      (starRingEnd ℂ) ⟪ψ,matrixAct (U : Matrix (Config 11 3) (Config 11 3) ℂ) ψ⟫_ℂ :=
    (inner_conj_symm (𝕜 := ℂ) _ _).symm
  rw [stateError,norm_sub_sq (𝕜 := ℂ),matrixAct_norm_of_unitary _ hU,hψ,hc]
  simp only [← expectation_inner]
  change (1 : ℝ)^2-2*((starRingEnd ℂ) (expectation ψ U)).re+1^2 = _
  rw [Complex.conj_re]
  ring

/-- A product of numbers in the closed unit disk has modulus at most that
of each of its factors. -/
theorem product_norm_le_factor {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) (i : I) : ‖∏ j, z j‖ ≤ ‖z i‖ := by
  rw [norm_prod,← mul_prod_erase univ (fun j => ‖z j‖) (mem_univ i)]
  have hp : (∏ j ∈ univ.erase i, ‖z j‖) ≤ 1 :=
    prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hz j)
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_one _)

/-- A small vector error of a supported physical tensor unitary forces each
local normalized trace close to the unit circle. -/
theorem localTrace_lower_of_error {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (S : Finset (Fin 11)) (hS : S.card ≤ 5)
    (U : Fin 11 → Matrix.unitaryGroup (Fin 3) ℂ) (hout : ∀ i, i ∉ S → U i = 1)
    (e : ℝ) (he : stateError (tensorUnitary U) ψ^2 ≤ e) (i : S) :
    1-e/2 ≤ ‖localTrace (U i : AME113Results.QutritMatrix)‖ := by
  have hsq := stateError_squared (tensorUnitary U) ψ hψ.1
  have hex : expectation ψ (tensorUnitary U) = ∏ j : S, localTrace (U j : AME113Results.QutritMatrix) :=
    ame_product_expectation hψ S hS _ (fun j hj => by rw [hout j hj]; rfl)
  have hr := Complex.re_le_norm (expectation ψ (tensorUnitary U))
  have hp := product_norm_le_factor (fun j : S => localTrace (U j : AME113Results.QutritMatrix))
    (fun j => localTrace_norm_le_one (U j)) i
  rw [← hex] at hp
  linarith

end
end AME113Results.ProductLocalFlatness
