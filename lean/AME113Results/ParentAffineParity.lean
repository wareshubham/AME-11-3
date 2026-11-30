import AME113Results.ParentParityCoordinates

/-! The actual affine product parity obtained from the rounded quantum Latin blocks. -/

namespace AME113Results.ParentAffineParity

open OpenQuantumProblem35 SixSiteCuts ParentQuantumBlocks ParentBlockBasis
open ParentParityCoordinates DiagonalTernaryParity QutritLatinAssignment QutritBlockRounding Finset
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem basisValue_sum (Q : AME113Results.QutritMatrix) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (hQ : Matrix.trace Q = 1) : (∑ b : Fin 3, basisValue Q U b) = 1 := by
  have hU : (U : AME113Results.QutritMatrix)*(U : AME113Results.QutritMatrix)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  have ht : Matrix.trace ((U : AME113Results.QutritMatrix)ᴴ*Q*(U : AME113Results.QutritMatrix)) = 1 := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul,hQ]
  have h := congrArg Complex.re ht
  simpa only [basisValue,Matrix.trace,Matrix.diag,Complex.re_sum,Complex.one_re] using h

theorem basisValue_outside (Q : AME113Results.QutritMatrix) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (hQ : Matrix.trace Q = 1) (a : Fin 3) :
    (∑ b : Fin 3, if a = b then 0 else basisValue Q U b) = 1-basisValue Q U a := by
  have he (b : Fin 3) :
      (if a = b then 0 else basisValue Q U b)+(if a = b then basisValue Q U b else 0) =
        basisValue Q U b := by split_ifs <;> simp
  have hs := sum_congr (s₁ := (univ : Finset (Fin 3))) rfl (fun b _ => he b)
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ a),basisValue_sum Q U hQ] at hs
  linarith

theorem rotated_block_diagonal (ψ : StateVector 11 3) (B : Cut) (k : Fin 11)
    (hk : k ∈ B.val) (U : Matrix.unitaryGroup (Fin 3) ℂ) (x : String5) (b : Fin 3) :
    (∑ z : AS.ConfigOn B.valᶜ 3,
      ‖(productBasisTransform (singleSiteBasis k (star U)) ψ)
        (AS.splice B.val (blockCoordinates B k hk (x,b)) z)‖^2) =
      basisValue (parentBlock ψ B k hk x) U b/243 := by
  let φ := productBasisTransform (singleSiteBasis k (star U)) ψ
  have hmatrix : parentBlock φ B k hk x =
      (U : AME113Results.QutritMatrix)ᴴ*parentBlock ψ B k hk x*(U : AME113Results.QutritMatrix) := by
    rw [parentBlock_singleSiteBasis]
    change (U : AME113Results.QutritMatrix)ᴴ*parentBlock ψ B k hk x*
      ((U : AME113Results.QutritMatrix)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_conjTranspose]
  have hm : parentBlock φ B k hk x b b =
      243*AS.reduced B.val φ (blockCoordinates B k hk (x,b)) (blockCoordinates B k hk (x,b)) := rfl
  have hr := congrArg Complex.re hm
  rw [hmatrix] at hr
  have hre : basisValue (parentBlock ψ B k hk x) U b =
      243*(AS.reduced B.val φ (blockCoordinates B k hk (x,b)) (blockCoordinates B k hk (x,b))).re := by
    simpa [basisValue,Complex.mul_re] using hr
  rw [← reduced_diagonal_re]
  dsimp only [φ] at hre
  linarith

/-- The probability lost by the actual block rounding gives the exact squared
vector error of a six-site diagonal product phase in the resulting product basis. -/
theorem affine_phase_error {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 3) (B : Cut) (k : Fin 11) (hk : k ∈ B.val)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) (a : Fin 5 → Trit) (f : (Fin 5 → Trit) → Trit)
    (hf : ∀ x, f x = f 0+∑ i, a i*x i) :
    let φ := productBasisTransform (singleSiteBasis k (star U)) ψ
    ‖matrixAct (phaseMatrix ζ (f 0) (cutSlopes B k hk a)) φ-φ‖^2 =
      3*((∑ x : String5, (1-basisValue (parentBlock ψ B k hk x) U (f x)))/243) := by
  dsimp only
  rw [phaseMatrix_error hζ,AS.sum_split B.val]
  rw [← (blockCoordinates B k hk).sum_comp]
  simp only [Fintype.sum_prod_type]
  simp_rw [affine_phase_on_block B k hk a f hf,sub_eq_zero]
  simp only [sum_ite_irrel,sum_const_zero]
  simp_rw [rotated_block_diagonal]
  have hout (x : String5) :
      (∑ b : Fin 3, if f x = b then 0 else basisValue (parentBlock ψ B k hk x) U b/243) =
        (1-basisValue (parentBlock ψ B k hk x) U (f x))/243 := by
    calc
      _ = (∑ b : Fin 3, if f x = b then 0 else basisValue (parentBlock ψ B k hk x) U b)/243 := by
        rw [sum_div]
        apply sum_congr rfl
        intro b _
        split_ifs <;> simp
      _ = _ := by rw [basisValue_outside _ U (parentBlock_trace hψ B k hk x)]
  simp_rw [hout]
  exact congrArg (fun t : ℝ => 3*t)
    (sum_div univ (fun x : String5 => 1-basisValue (parentBlock ψ B k hk x) U (f x)) 243).symm

end
end AME113Results.ParentAffineParity
