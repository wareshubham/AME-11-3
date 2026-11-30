import AME113Results.ParentDensitySpectrum
import AME113Results.ParentProductMarginals
import AME113Results.ParentWeylPurity

/-! The actual one-site eigenbasis of a physical state. -/

namespace AME113Results.ParentOneSiteSpectrum

open OpenQuantumProblem35 Finset AS ParentDensitySpectrum ParentProductMarginals
  ParentPartialTrace ParentWeylPurity
open scoped BigOperators Matrix ComplexOrder

noncomputable section

variable {n : ℕ}

def oneConfigEquiv (i : Fin n) : Fin 3 ≃ ConfigOn ({i} : Finset (Fin n)) 3 where
  toFun a _ := a
  invFun a := a ⟨i, mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv a := by
    funext j
    change a ⟨i, mem_singleton_self i⟩ = a j
    apply congrArg a
    exact Subtype.ext (mem_singleton.mp j.property).symm

def oneMarginal (ψ : StateVector n 3) (i : Fin n) : QutritMatrix :=
  (reduced {i} ψ).submatrix (oneConfigEquiv i) (oneConfigEquiv i)

theorem oneMarginal_posSemidef (ψ : StateVector n 3) (i : Fin n) :
    (oneMarginal ψ i).PosSemidef :=
  (reduced_posSemidef {i} ψ).submatrix (oneConfigEquiv i)

theorem reduced_trace_eq_norm_sq (ψ : StateVector n 3) (S : Finset (Fin n)) :
    Matrix.trace (reduced S ψ) = (‖ψ‖^2 : ℝ) := by
  rw [reduced_trace, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  exact AME113.mul_star_self_eq (ψ x)

theorem oneMarginal_trace (ψ : StateVector n 3) (i : Fin n) :
    Matrix.trace (oneMarginal ψ i) = (‖ψ‖^2 : ℝ) := by
  calc
    _ = Matrix.trace (reduced {i} ψ) := (oneConfigEquiv i).sum_comp _
    _ = _ := reduced_trace_eq_norm_sq ψ {i}

theorem oneMarginal_trace_one (ψ : StateVector n 3) (hψ : IsNormalized ψ) (i : Fin n) :
    Matrix.trace (oneMarginal ψ i) = 1 := by
  rw [oneMarginal_trace, hψ]
  norm_num

theorem oneMarginal_purity (ψ : StateVector n 3) (i : Fin n) :
    (Matrix.trace (oneMarginal ψ i * oneMarginal ψ i)).re = purity {i} ψ := by
  have he := trace_reindex (oneConfigEquiv i) (reduced {i} ψ) (reduced {i} ψ)
  have hh : (oneMarginal ψ i).IsHermitian := (oneMarginal_posSemidef ψ i).1
  change Matrix.trace ((oneMarginal ψ i)ᴴ * oneMarginal ψ i) = _ at he
  rw [hh.eq, reduced_hermitian, ← purity_eq_trace] at he
  exact congrArg Complex.re he

theorem subProductMatrix_one (i : Fin n) (U : Fin n → QutritMatrix) :
    (subProductMatrix {i} U).submatrix (oneConfigEquiv i) (oneConfigEquiv i) = U i := by
  ext a b
  change (∏ j : ({i} : Finset (Fin n)), U j a b) = U i a b
  exact (Finset.prod_coe_sort ({i} : Finset (Fin n))
    (fun j : Fin n => (U j : Matrix (Fin 3) (Fin 3) ℂ) a b)).trans (Finset.prod_singleton _ _)

theorem oneMarginal_local_unitary (ψ : StateVector n 3) (i : Fin n)
    (U : Fin n → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i)) :
    oneMarginal (productBasisTransform U ψ) i = U i * oneMarginal ψ i * (U i)ᴴ := by
  unfold oneMarginal
  rw [reduced_local_unitary ψ {i} U hU]
  rw [← Matrix.submatrix_mul_equiv _ _ (oneConfigEquiv i) (oneConfigEquiv i) (oneConfigEquiv i),
    ← Matrix.submatrix_mul_equiv _ _ (oneConfigEquiv i) (oneConfigEquiv i) (oneConfigEquiv i),
    ← Matrix.conjTranspose_submatrix, subProductMatrix_one]

def localEigenbasis (ψ : StateVector n 3) (i : Fin n) : QutritMatrix :=
  star ((oneMarginal_posSemidef ψ i).1.eigenvectorUnitary : QutritMatrix)

theorem localEigenbasis_unitary (ψ : StateVector n 3) (i : Fin n) :
    IsQutritUnitary (localEigenbasis ψ i) := by
  let V := (oneMarginal_posSemidef ψ i).1.eigenvectorUnitary
  change (star (V : QutritMatrix)) * (star (V : QutritMatrix))ᴴ = 1 ∧
    (star (V : QutritMatrix))ᴴ * (star (V : QutritMatrix)) = 1
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact ⟨Unitary.coe_star_mul_self V, Unitary.coe_mul_star_self V⟩

def eigenbasisState (ψ : StateVector n 3) : StateVector n 3 :=
  productBasisTransform (localEigenbasis ψ) ψ

theorem eigenbasisState_normalized (ψ : StateVector n 3) (hψ : IsNormalized ψ) :
    IsNormalized (eigenbasisState ψ) := by
  exact (norm_productBasisTransform ψ (localEigenbasis ψ) (localEigenbasis_unitary ψ)).trans hψ

theorem eigenbasisState_oneMarginal (ψ : StateVector n 3) (i : Fin n) :
    oneMarginal (eigenbasisState ψ) i =
      Matrix.diagonal (fun a => ((oneMarginal_posSemidef ψ i).1.eigenvalues a : ℂ)) := by
  rw [eigenbasisState, oneMarginal_local_unitary ψ i _ (localEigenbasis_unitary ψ)]
  have h := (oneMarginal_posSemidef ψ i).1.conjStarAlgAut_star_eigenvectorUnitary
  simpa only [Unitary.conjStarAlgAut_apply, localEigenbasis, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, Function.comp_def,
    RCLike.ofReal_eq_complex_ofReal] using h

def hitValue (ψ : StateVector n 3) (i : Fin n) : Fin 3 :=
  topIndex (oneMarginal_posSemidef ψ i).1

def oneMissRate (ψ : StateVector n 3) (i : Fin n) : ℝ :=
  missRate (oneMarginal_posSemidef ψ i).1

theorem oneMissRate_nonneg (ψ : StateVector n 3) (hψ : IsNormalized ψ) (i : Fin n) :
    0 ≤ oneMissRate ψ i :=
  missRate_nonneg (oneMarginal_posSemidef ψ i) (oneMarginal_trace_one ψ hψ i)

theorem oneImpurity_linear (ψ : StateVector n 3) (hψ : IsNormalized ψ) (i : Fin n) :
    oneMissRate ψ i ≤ 1-purity {i} ψ := by
  have h := impurity_ge_missRate (oneMarginal_posSemidef ψ i) (oneMarginal_trace_one ψ hψ i)
  simpa only [impurity, oneMarginal_purity, oneMissRate] using h

theorem oneImpurity_quadratic (ψ : StateVector n 3) (hψ : IsNormalized ψ) (i : Fin n) :
    2*oneMissRate ψ i*(1-oneMissRate ψ i) ≤ 1-purity {i} ψ := by
  have h := impurity_ge_quadratic (oneMarginal_posSemidef ψ i) (oneMarginal_trace_one ψ hψ i)
  simpa only [impurity, oneMarginal_purity, oneMissRate] using h

end

end AME113Results.ParentOneSiteSpectrum
