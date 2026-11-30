import AME113Results.ProductUnitaryAlgebra
import AME113Results.ParentWeylPurity
import AME113Results.QutritRootSpectrum

/-! Exact vector-error and marginal formulas for genuine diagonal ternary product operators. -/

namespace AME113Results.DiagonalTernaryParity

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

theorem character_sum {ι : Type*} {ζ : ℂ} (hζ : ζ^3 = 1)
    (s : Finset ι) (a : ι → Trit) :
    ternaryCharacter ζ (∑ i ∈ s, a i) = ∏ i ∈ s, ternaryCharacter ζ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,ternaryCharacter_add hζ,ih]

theorem character_distance_sq {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (t : Trit) :
    ‖ternaryCharacter ζ t-1‖^2 = if t = 0 then 0 else 3 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
  rw [Complex.normSq_eq_norm_sq,ternaryCharacter_norm hζ.pow_eq_one]
  simp only [map_one,mul_one,one_pow,ternaryCharacter_re hζ]
  by_cases ht : t = 0 <;> norm_num [ht]

def coordinateProduct (a : Trit) (j : Fin 3) : Trit := @Mul.mul Trit inferInstance a j

def slopeClock (ζ : ℂ) (a : Trit) : QutritMatrix :=
  Matrix.diagonal fun j : Fin 3 => ternaryCharacter ζ (coordinateProduct a j)

theorem productMatrix_diagonal (d : Fin n → Fin 3 → ℂ) :
    productMatrix (fun i => Matrix.diagonal (d i)) = Matrix.diagonal (fun x => ∏ i, d i (x i)) := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [productMatrix]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem slopeClock_product {ζ : ℂ} (hζ : ζ^3 = 1) (a : Fin n → Trit) :
    productMatrix (fun i => slopeClock ζ (a i)) =
      Matrix.diagonal (fun x => ternaryCharacter ζ (∑ i, coordinateProduct (a i) (x i))) := by
  simp only [slopeClock]
  rw [productMatrix_diagonal]
  congr 1
  funext x
  exact (character_sum hζ univ (fun i => coordinateProduct (a i) (x i))).symm

def phaseMatrix (ζ : ℂ) (c : Trit) (a : Fin n → Trit) :
    Matrix (Config n 3) (Config n 3) ℂ :=
  ternaryCharacter ζ c • productMatrix (fun i => slopeClock ζ (a i))

theorem phaseMatrix_diagonal {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) (a : Fin n → Trit) :
    phaseMatrix ζ c a = Matrix.diagonal (fun x => ternaryCharacter ζ (c+∑ i, coordinateProduct (a i) (x i))) := by
  rw [phaseMatrix,slopeClock_product hζ,← Matrix.diagonal_smul]
  congr 1
  funext x
  exact (ternaryCharacter_add hζ _ _).symm

/-- The squared vector error of an actual ternary product phase is exactly
three times its probability of violating the corresponding affine equation. -/
theorem phaseMatrix_error {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (c : Trit) (a : Fin n → Trit) (ψ : StateVector n 3) :
    ‖matrixAct (phaseMatrix ζ c a) ψ-ψ‖^2 =
      3*∑ x : Config n 3, if c+∑ i, coordinateProduct (a i) (x i) = 0 then 0 else ‖ψ x‖^2 := by
  rw [phaseMatrix_diagonal hζ.pow_eq_one,EuclideanSpace.norm_sq_eq,mul_sum]
  apply sum_congr rfl
  intro x _
  change ‖(Matrix.diagonal (fun y : Config n 3 => ternaryCharacter ζ (c+∑ i, coordinateProduct (a i) (y i))) *ᵥ ψ) x-ψ x‖^2 = _
  rw [Matrix.mulVec_diagonal,← sub_one_mul,norm_mul,mul_pow,character_distance_sq hζ]
  split_ifs <;> simp

theorem reduced_diagonal_re (ψ : StateVector n 3) (S : Finset (Fin n))
    (a : AS.ConfigOn S 3) :
    (AS.reduced S ψ a a).re = ∑ z : AS.ConfigOn Sᶜ 3, ‖ψ (AS.splice S a z)‖^2 := by
  simp only [AS.reduced,Complex.re_sum,AME113.mul_star_self_eq,Complex.ofReal_re]

/-- A probability depending only on a selected subsystem is the corresponding
sum of diagonal entries of the actual reduced state. -/
theorem subsystem_outside_mass (ψ : StateVector n 3) (S : Finset (Fin n))
    (p : AS.ConfigOn S 3 → Trit) :
    (∑ x : Config n 3, if p (fun i : S => x i) = 0 then 0 else ‖ψ x‖^2) =
      ∑ a : AS.ConfigOn S 3, if p a = 0 then 0 else (AS.reduced S ψ a a).re := by
  rw [AS.sum_split S]
  apply sum_congr rfl
  intro a _
  simp only [AS.splice_mem]
  by_cases hp : p a = 0
  · simp [hp]
  · simp only [if_neg hp,reduced_diagonal_re]

end
end AME113Results.DiagonalTernaryParity
