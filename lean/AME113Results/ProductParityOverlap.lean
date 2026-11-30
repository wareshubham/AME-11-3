import AME113Results.ApproximateProductParity
import AME113Results.ProductLocalFlatness

/-! Actual overlap commutators of the approximate six-site product parities. -/

namespace AME113Results.ProductParityOverlap

open OpenQuantumProblem35 SixSiteCuts ApproximateProductParity ProductUnitaryAlgebra
open ProductLocalFlatness Finset
open scoped BigOperators Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem cut_intersection_card_le_five (B C : Cut) (hne : B ≠ C) :
    (B.val ∩ C.val).card ≤ 5 := by
  have hle : (B.val ∩ C.val).card ≤ 6 := (card_le_card inter_subset_left).trans_eq B.property
  by_contra hgt
  have he : B.val ∩ C.val = B.val := eq_of_subset_of_card_le inter_subset_left (by
    rw [B.property]; omega)
  have hBC : B.val ⊆ C.val := by
    intro i hi
    exact (mem_inter.mp (he.symm ▸ hi)).2
  apply hne
  apply Subtype.ext
  exact eq_of_subset_of_card_le hBC (by rw [B.property,C.property])

/-- Scalar ternary offsets cancel from the actual unitary commutator. -/
theorem parity_commutator_tensor {ζ : ℂ} (hζ : ζ^3 = 1) {B C : Cut}
    (p : Data ζ B) (q : Data ζ C) :
    unitaryCommutator (p.unitary hζ) (q.unitary hζ) =
      tensorUnitary (fun i => unitaryCommutator (p.localUnitary i) (q.localUnitary i)) := by
  rw [← tensorUnitary_commutator]
  apply Subtype.ext
  change (((p.unitary hζ : Matrix (Config 11 3) (Config 11 3) ℂ)*
      (q.unitary hζ : Matrix (Config 11 3) (Config 11 3) ℂ))*
      (p.unitary hζ : Matrix (Config 11 3) (Config 11 3) ℂ)ᴴ)*
      (q.unitary hζ : Matrix (Config 11 3) (Config 11 3) ℂ)ᴴ = _
  rw [p.unitary_coe,q.unitary_coe]
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ternaryCharacter_star hζ,← ternaryCharacter_add hζ]
  have hsum : -q.offset+(-p.offset+(q.offset+p.offset)) = 0 := by abel
  rw [hsum,ternaryCharacter_zero,one_smul]
  rfl

theorem parity_local_commutator_outside {ζ : ℂ} {B C : Cut}
    (p : Data ζ B) (q : Data ζ C) (i : Fin 11) (hi : i ∉ B.val ∩ C.val) :
    unitaryCommutator (p.localUnitary i) (q.localUnitary i) = 1 := by
  by_cases hiB : i ∈ B.val
  · have hiC : i ∉ C.val := fun hiC => hi (mem_inter.mpr ⟨hiB,hiC⟩)
    rw [q.outside i hiC]
    simp [unitaryCommutator]
  · rw [p.outside i hiB]
    simp [unitaryCommutator]

/-- The overlap-flatness consequence uses the actual physical state errors
of the two product parities, with no assumed commutation certificate. -/
theorem parity_local_trace_lower {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : ζ^3 = 1) {B C : Cut} (hne : B ≠ C)
    (p : Data ζ B) (q : Data ζ C) (i : Fin 11) (hiB : i ∈ B.val) (hiC : i ∈ C.val) :
    1-2*(stateError (p.unitary hζ) ψ+stateError (q.unitary hζ) ψ)^2 ≤
      ‖localTrace (unitaryCommutator (p.localUnitary i) (q.localUnitary i))‖ := by
  let s := stateError (p.unitary hζ) ψ+stateError (q.unitary hζ) ψ
  have hs : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have he := stateError_commutator (p.unitary hζ) (q.unitary hζ) ψ
  rw [parity_commutator_tensor hζ p q] at he
  have he2 : stateError (tensorUnitary (fun j =>
      unitaryCommutator (p.localUnitary j) (q.localUnitary j))) ψ^2 ≤ 4*s^2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤2) hs)).mpr he
    unfold stateError
    nlinarith
  have ht := localTrace_lower_of_error hψ (B.val ∩ C.val)
    (cut_intersection_card_le_five B C hne)
    (fun j => unitaryCommutator (p.localUnitary j) (q.localUnitary j))
    (parity_local_commutator_outside p q) (4*s^2) he2 ⟨i,mem_inter.mpr ⟨hiB,hiC⟩⟩
  dsimp only [s] at ht
  nlinarith

end
end AME113Results.ProductParityOverlap
