import AME113Results.ProductParityOverlap
import AME113Results.QutritDeterminantPhaseRounding

/-! Physical overlap flatness forces the constructed local parities to commute projectively. -/

namespace AME113Results.ParentProjectiveCommutation

open OpenQuantumProblem35 SixSiteCuts ApproximateProductParity ProductUnitaryAlgebra
open ProductParityOverlap ProductLocalFlatness QutritDeterminantPhaseRounding
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem commutator_distance_eq_projective (U V : Matrix.unitaryGroup (Fin 3) ℂ) (q : ℂ) :
    ‖(unitaryCommutator U V : QutritMatrix)-q • (1 : QutritMatrix)‖ =
      ‖(U : QutritMatrix)*(V : QutritMatrix)-q • ((V : QutritMatrix)*(U : QutritMatrix))‖ := by
  have hU : (U : QutritMatrix)ᴴ*(U : QutritMatrix) = 1 := Unitary.coe_star_mul_self U
  have hV : (V : QutritMatrix)ᴴ*(V : QutritMatrix) = 1 := Unitary.coe_star_mul_self V
  have he : ((unitaryCommutator U V : QutritMatrix)-q • (1 : QutritMatrix))*
      ((V*U : Matrix.unitaryGroup (Fin 3) ℂ) : QutritMatrix) =
        (U : QutritMatrix)*(V : QutritMatrix)-q • ((V : QutritMatrix)*(U : QutritMatrix)) := by
    rw [sub_mul,Matrix.smul_mul,Matrix.one_mul]
    congr 1
    change (((U : QutritMatrix)*(V : QutritMatrix)*(U : QutritMatrix)ᴴ)*(V : QutritMatrix)ᴴ)*
      ((V : QutritMatrix)*(U : QutritMatrix)) = (U : QutritMatrix)*(V : QutritMatrix)
    calc
      _ = ((U : QutritMatrix)*(V : QutritMatrix))*
        (((U : QutritMatrix)ᴴ*((V : QutritMatrix)ᴴ*(V : QutritMatrix)))*(U : QutritMatrix)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.mul_one,hU,Matrix.mul_one]
  rw [← he,CStarRing.norm_mul_coe_unitary]

theorem cube_root_eq_character {ζ q : ℂ} (hζ : IsPrimitiveRoot ζ 3) (hq : q^3 = 1) :
    ∃ t : Trit, ternaryCharacter ζ t = q := by
  obtain ⟨j,hj,he⟩ := hζ.eq_pow_of_pow_eq_one hq
  refine ⟨(j : Trit),?_⟩
  rw [ternaryCharacter,ZMod.val_natCast,Nat.mod_eq_of_lt hj]
  exact he

/-- The `6ε` projective-commutator estimate follows from the actual state
errors of two distinct six-cut parities and the physical AME marginal. -/
theorem parity_projective_commutation {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {B C : Cut} (hne : B ≠ C)
    (p : Data ζ B) (q : Data ζ C) (i : Fin 11) (hiB : i ∈ B.val) (hiC : i ∈ C.val)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : 48*ε^2 < 1/4)
    (hp : stateError (p.unitary hζ.pow_eq_one) ψ ≤ ε)
    (hq : stateError (q.unitary hζ.pow_eq_one) ψ ≤ ε) :
    ∃ t : Trit,
      ‖(p.localUnitary i : QutritMatrix)*(q.localUnitary i : QutritMatrix)-
        ternaryCharacter ζ t • ((q.localUnitary i : QutritMatrix)*(p.localUnitary i : QutritMatrix))‖ ≤ 6*ε := by
  let s := stateError (p.unitary hζ.pow_eq_one) ψ+stateError (q.unitary hζ.pow_eq_one) ψ
  have hs : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hse : s ≤ 2*ε := by dsimp only [s]; linarith
  have hss : 12*s^2 < 1/4 := by
    have hb := (sq_le_sq₀ hs (mul_nonneg (by norm_num : (0:ℝ)≤2) hε)).mpr hse
    nlinarith
  have ht := parity_local_trace_lower hψ hζ.pow_eq_one hne p q i hiB hiC
  have htrace : 1-2*s^2 ≤ ‖Matrix.trace
      (unitaryCommutator (p.localUnitary i) (q.localUnitary i) : QutritMatrix)/3‖ := by
    simpa only [localTrace,div_eq_mul_inv,mul_comm,one_mul] using ht
  obtain ⟨z,hz,hclose⟩ := exists_commutator_cube_root_of_trace
    (p.localUnitary i) (q.localUnitary i) hs hss htrace
  obtain ⟨t,ht⟩ := cube_root_eq_character hζ hz
  refine ⟨t,?_⟩
  rw [ht,← commutator_distance_eq_projective]
  exact hclose.trans (by linarith)

end
end AME113Results.ParentProjectiveCommutation
