import AME113Results.ParentCommutatorGram
import AME113Results.QutritHermitianCoordinates

/-! The physical Gram fixes identity and has the balanced qutrit index symmetry. -/

namespace AME113Results.ParentGramTensor

open OpenQuantumProblem35 SixSiteCuts ParentCommutatorGram ParentOverlapMoment
open ParentChoiGram ComplementaryChoiGram SharedSiteTrace QutritHermitianCoordinates Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

/-- Identity represented in the same matrix-unit coordinates as the Gram. -/
def identityVector : Idx → ℂ := matrixVector (1 : QMat)

/-- The extra input-index symmetry comes from equality of the actual complementary Grams. -/
theorem parentGram_inner_swap {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (a b c d : Fin 3) :
    parentGram ψ B i hi (a,b) (c,d) = parentGram ψ B i hi (a,c) (b,d) := by
  let v := tripartiteState ψ B i hi
  have he : gram (leftMarginal v) a b c d = gram (leftMarginal v) d b c a := by
    calc
      _ = gram (rightMarginal v) a b c d := by
        exact congrArg (fun f => f a b c d) (parent_complementary_gram hψ B i hi)
      _ = _ := pure_gram_exchange v a b c d
  change (729 : ℂ)*gram (leftMarginal v) a b c d =
    (729 : ℂ)*gram (leftMarginal v) a c b d
  rw [he, gram_pair_reverse]

/-- Identity is a fixed eigenvector, proved from the physical flat marginals. -/
theorem parentGram_fixes_identity {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    parentGram ψ B i hi *ᵥ identityVector = identityVector := by
  ext p
  rcases p with ⟨a,b⟩
  have he : (parentGram ψ B i hi *ᵥ identityVector) (a,b) =
      (729 : ℂ) * ∑ c, gram (leftMarginal (tripartiteState ψ B i hi)) a b c c := by
    simp [parentGram, Matrix.mulVec, dotProduct, identityVector, matrixVector,
      Matrix.one_apply, Fintype.sum_prod_type, gramMatrix, mul_sum]
  rw [he, gram_input_contraction _ (1/243) (traceInput_left_ame hψ B i hi),
    traceOuter_leftMarginal, sharedMarginal_ame hψ]
  simp only [identityVector, matrixVector, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp [Matrix.one_apply, eq_comm]

/-- Contraction on the other matrix-unit pair is the same identity equation. -/
theorem parentGram_square_contraction {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) (a b : Fin 3) :
    ∑ c, parentGram ψ B i hi (a,c) (b,c) = (1 : QMat) a b := by
  have h := congrFun (parentGram_fixes_identity hψ B i hi) (a,b)
  have hx : ∑ c, parentGram ψ B i hi (a,b) (c,c) = (1 : QMat) a b := by
    simpa [Matrix.mulVec, dotProduct, identityVector, matrixVector,
      Matrix.one_apply, Fintype.sum_prod_type] using h
  calc
    _ = ∑ c, parentGram ψ B i hi (a,b) (c,c) := by
      apply sum_congr rfl
      intro c _
      exact parentGram_inner_swap hψ B i hi a c b c
    _ = _ := hx

/-- The real Hermitian spectral theorem applies to the actual physical Gram. -/
theorem parentGram_preservesHermitian (ψ : StateVector 11 3)
    (B : Cut) (i : Fin 11) (hi : i ∈ B.val) :
    PreservesHermitian (parentGram ψ B i hi) := by
  intro X hX
  have hh := gram_preservesHermitian (leftMarginal (tripartiteState ψ B i hi))
    (leftMarginal_hermitian _) X hX
  have he : coordinateMatrix (parentGram ψ B i hi *ᵥ matrixVector X) =
      (729 : ℂ) • coordinateMatrix
        (gramMatrix (leftMarginal (tripartiteState ψ B i hi)) *ᵥ matrixVector X) := by
    ext a b
    simp [coordinateMatrix, parentGram, Matrix.smul_mulVec]
  rw [he]
  exact hh.smul (by change star (729 : ℂ) = 729; norm_num)

end
end AME113Results.ParentGramTensor
