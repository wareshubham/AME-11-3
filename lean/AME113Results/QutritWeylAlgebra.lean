import AME113Results.QutritMonomial
import AME113Results.WeylSpectrum
import AME113Results.WeylParseval

/-! The exact three-dimensional Weyl algebra and its Hilbert–Schmidt coefficients. -/
namespace AME113Results.QutritWeylAlgebra

open OpenQuantumProblem35 QutritTopRay QutritRayGeometry QutritRootSpectrum QutritFrobenius
  QutritWeylCoordinates QutritClockBands QutritMonomial Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

@[simp] theorem default_one : (default : Fin 1) = 0 := rfl

theorem one_sum {α β : Type*} [Fintype α] [AddCommMonoid β] (f : α → β) :
    (∑ x : Fin 1 → α, f (x 0)) = ∑ a : α, f a := by
  simpa using (Equiv.funUnique (Fin 1) α).sum_comp f

theorem one_sum_all {α β : Type*} [Fintype α] [AddCommMonoid β]
    (f : (Fin 1 → α) → β) :
    (∑ x : Fin 1 → α, f x) = ∑ a : α, f (fun _ => a) := by
  calc
    _ = ∑ a : α, f ((Equiv.funUnique (Fin 1) α).symm a) :=
      ((Equiv.funUnique (Fin 1) α).symm.sum_comp f).symm
    _ = _ := sum_congr rfl fun a _ => congrArg f (by funext i; rfl)

theorem local_mul {ζ : ℂ} (hζ : ζ^3 = 1) (u v : Trit × Trit) :
    weyl ζ u*weyl ζ v = ternaryCharacter ζ (u.2*v.1) • weyl ζ (u+v) := by
  ext i j
  have h := congrArg (fun M => M (fun _ : Fin 1 => i) (fun _ => j))
    (weyl_mul hζ (fun _ : Fin 1 => u) (fun _ => v))
  change (∑ k, localWeyl ζ u i k*localWeyl ζ v k j) =
    ternaryCharacter ζ (u.2*v.1)*localWeyl ζ (u+v) i j
  simpa only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,weylMatrix,
    weylProductPhase,Fintype.prod_unique,Fintype.sum_unique,default_one,Pi.add_apply,one_sum_all] using h

theorem local_star {ζ : ℂ} (hζ : ζ^3 = 1) (v : Trit × Trit) :
    (weyl ζ v)ᴴ = ternaryCharacter ζ (v.2*v.1) • weyl ζ (-v) := by
  ext i j
  have h := congrArg (fun M => M (fun _ : Fin 1 => i) (fun _ => j))
    (weyl_conjTranspose hζ (fun _ : Fin 1 => v))
  change star (localWeyl ζ v j i) = ternaryCharacter ζ (v.2*v.1)*localWeyl ζ (-v) i j
  simpa only [Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,weylMatrix,
    weylProductPhase,Fintype.prod_unique,Fintype.sum_unique,default_one,Pi.neg_apply] using h

@[simp] theorem local_zero (ζ : ℂ) : weyl ζ 0 = 1 := by
  ext i j
  exact localWeyl_zero ζ i j

theorem local_trace_orthogonal {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (u v : Trit × Trit) :
    Matrix.trace ((weyl ζ u)ᴴ*weyl ζ v) = if u = v then 3 else 0 := by
  have h := weyl_trace_orthogonal hζ (fun _ : Fin 1 => u) (fun _ => v)
  have he : (fun _ : Fin 1 => u) = (fun _ => v) ↔ u = v := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; subst v; rfl
  change (∑ i, ∑ j, star (localWeyl ζ u j i)*localWeyl ζ v j i) = _
  simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    weylMatrix,Fintype.prod_unique,default_one,one_sum_all,he,card_config,pow_one,Nat.cast_ofNat] using h

theorem local_unitary {ζ : ℂ} (hζ : ζ^3 = 1) (v : Trit × Trit) :
    weyl ζ v ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,local_star hζ,Matrix.smul_mul,local_mul hζ,
    smul_smul,← ternaryCharacter_add hζ]
  have he : v.2*v.1+(-v).2*v.1 = 0 := by simp
  rw [he,neg_add_cancel,local_zero,ternaryCharacter_zero,one_smul]

def weylUnitary {ζ : ℂ} (hζ : ζ^3 = 1) (v : Trit × Trit) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨weyl ζ v,local_unitary hζ v⟩

theorem local_pow_three {ζ : ℂ} (hζ : ζ^3 = 1) (v : Trit × Trit) : (weyl ζ v)^3 = 1 := by
  have h3 : v+v+v = 0 := by
    have ht : ∀ t : Trit, t+t+t = 0 := by decide +kernel
    exact Prod.ext (ht v.1) (ht v.2)
  rw [pow_succ,pow_two,local_mul hζ,Matrix.smul_mul,local_mul hζ,
    smul_smul,← ternaryCharacter_add hζ,h3,local_zero]
  have hp : v.2*v.1+(v+v).2*v.1 = 0 := by
    change v.2*v.1+(v.2+v.2)*v.1 = 0
    calc
      _ = (3 : Trit)*(v.2*v.1) := by ring
      _ = 0 := by rw [show (3 : Trit) = 0 from rfl,zero_mul]
  rw [hp,ternaryCharacter_zero,one_smul]

theorem local_parseval {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (W : QutritMatrix) :
    (∑ v : Trit × Trit, ‖Matrix.trace ((weyl ζ v)ᴴ*W)‖^2) = 3*frobSq W := by
  have h := weyl_parseval hζ (fun x y : Config 1 3 => W (x 0) (y 0))
  change (∑ v : PauliLabel 1, ‖∑ x : Config 1 3, ∑ y : Config 1 3,
    star (weylMatrix ζ v y x)*W (y 0) (x 0)‖^2) = _ at h
  change (∑ v : Trit × Trit, ‖∑ i, ∑ j, star (localWeyl ζ v j i)*W j i‖^2) = _
  simpa only [weylMatrix,Fintype.prod_unique,default_one,one_sum_all,card_config,pow_one,Nat.cast_ofNat,frobSq] using h

def coeff (ζ : ℂ) (v : Trit × Trit) (W : QutritMatrix) : ℂ :=
  (1/3 : ℂ)*Matrix.trace ((weyl ζ v)ᴴ*W)

theorem coeff_weyl {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (u v : Trit × Trit) :
    coeff ζ u (weyl ζ v) = if u = v then 1 else 0 := by
  rw [coeff,local_trace_orthogonal hζ]
  split_ifs <;> norm_num

theorem coeff_smul (ζ : ℂ) (v : Trit × Trit) (c : ℂ) (W : QutritMatrix) :
    coeff ζ v (c • W) = c*coeff ζ v W := by
  simp only [coeff,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  ring

theorem coeff_sub (ζ : ℂ) (v : Trit × Trit) (W A : QutritMatrix) :
    coeff ζ v (W-A) = coeff ζ v W-coeff ζ v A := by
  simp only [coeff,Matrix.trace_sub,mul_sub]

theorem coeff_parseval {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) (W : QutritMatrix) :
    frobSq W = 3*∑ v : Trit × Trit, ‖coeff ζ v W‖^2 := by
  simp only [coeff,norm_mul,mul_pow,← mul_sum]
  norm_num
  rw [local_parseval hζ W]
  ring

end
end AME113Results.QutritWeylAlgebra
