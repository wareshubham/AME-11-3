import AME113Results.WeylDephasing
import AME113Results.WeylSectors

namespace AME113Results

open Finset OpenQuantumProblem35
open scoped BigOperators Matrix InnerProductSpace

theorem inner_weyl_eigenvectors_factor {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (φ ψ : StateVector n 3) {a b : ℂ}
    (ha : matrixAct (weylMatrix ζ u) φ = a • φ)
    (hb : matrixAct (weylMatrix ζ u) ψ = b • ψ)
    (hinner : ⟪φ,ψ⟫_ℂ ≠ 0) : star a * b = 1 := by
  have h := matrixAct_inner_of_unitary _ (weyl_conjTranspose_mul_self hζ u) φ ψ
  rw [ha, hb, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  exact mul_right_cancel₀ hinner (h.trans (one_mul _).symm)

theorem weyl_eigenvalues_eq_of_nonorthogonal {n : ℕ} {ζ : ℂ} (hζ : ζ^3 = 1)
    (u : PauliLabel n) (φ ψ : StateVector n 3) (hφ : ‖φ‖ = 1) {a b : ℂ}
    (ha : matrixAct (weylMatrix ζ u) φ = a • φ)
    (hb : matrixAct (weylMatrix ζ u) ψ = b • ψ)
    (hinner : ⟪φ,ψ⟫_ℂ ≠ 0) : a = b := by
  have ha' : ⟪φ,φ⟫_ℂ ≠ 0 := by rw [inner_self_eq_norm_sq_to_K, hφ]; norm_num
  have h₁ := inner_weyl_eigenvectors_factor hζ u φ φ ha ha ha'
  have h₂ := inner_weyl_eigenvectors_factor hζ u φ ψ ha hb hinner
  have hn : star a ≠ 0 := by intro h; simp [h] at h₁
  exact mul_left_cancel₀ hn (h₁.trans h₂.symm)

theorem weyl_expectation_sector_eigenvalue {n : ℕ} {ζ : ℂ}
    {L : Submodule Trit (PauliLabel n)} {c : L → ℂ}
    (φ : StateVector n 3) (hφ : ‖φ‖ = 1) (hsec : φ ∈ weylSector ζ L c) (u : L) :
    expectation φ (weylMatrix ζ u.val) = c u := by
  rw [expectation_inner, mem_weylSector.mp hsec u, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hφ]
  norm_num

theorem weyl_expectation_zero_outside_maximal {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L : Submodule Trit (PauliLabel n)} (hL : IsIsotropic L) (hd : Module.finrank Trit L = n)
    {c : L → ℂ} (φ : StateVector n 3) (hφ : ‖φ‖ = 1) (hsec : φ ∈ weylSector ζ L c)
    {u : PauliLabel n} (hu : u ∉ L) : expectation φ (weylMatrix ζ u) = 0 := by
  rw [← pauliCentralizer_eq_of_maximal hL hd, mem_pauliCentralizer] at hu
  push Not at hu
  obtain ⟨w, hw, hcomm⟩ := hu
  have hnorm : (∑ x : Config n 3, ‖φ x‖^2) = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : Config n 3 => ℂ), hφ, one_pow]
  exact weyl_noncommuting_expectation_zero hζ φ hnorm u w (weylSector_eigenvector hsec ⟨w,hw⟩) hcomm

/-- Weyl operators span the transitions between any two nonzero state vectors. -/
theorem exists_nonzero_weyl_transition {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (φ ψ : StateVector n 3) (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    ∃ u : PauliLabel n, ⟪φ,matrixAct (weylMatrix ζ u) ψ⟫_ℂ ≠ 0 := by
  let A : Matrix (Config n 3) (Config n 3) ℂ := Matrix.vecMulVec (φ : Config n 3 → ℂ) (star ψ)
  have ha (u : PauliLabel n) : Matrix.trace ((weylMatrix ζ u)ᴴ * A) =
      ⟪matrixAct (weylMatrix ζ u) ψ, φ⟫_ℂ := by
    dsimp only [A]
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
    change (star (ψ : Config n 3 → ℂ)) ⬝ᵥ ((matrixAct (weylMatrix ζ u)ᴴ φ) : Config n 3 → ℂ) = _
    rw [star_dotProduct_eq_state_inner]
    exact (matrixAct_inner_adjoint _ _ _).symm
  by_contra h
  push Not at h
  have hz (u : PauliLabel n) : Matrix.trace ((weylMatrix ζ u)ᴴ * A) = 0 := by
    rw [ha]
    exact inner_eq_zero_symm.mp (h u)
  have hpa := weyl_parseval hζ A
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hpa
  have hs : (∑ i, ∑ j, ‖A i j‖^2) = ‖φ‖^2*‖ψ‖^2 := by
    simp only [A, Matrix.vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow, ← mul_sum]
    rw [← sum_mul, ← PiLp.norm_sq_eq_of_L2 (fun _ : Config n 3 => ℂ),
      ← PiLp.norm_sq_eq_of_L2 (fun _ : Config n 3 => ℂ)]
  rw [hs] at hpa
  have hcard : (0 : ℝ) < Fintype.card (Config n 3) := by exact_mod_cast Fintype.card_pos
  exact (mul_pos hcard (mul_pos (pow_pos (norm_pos_iff.mpr hφ) _) (pow_pos (norm_pos_iff.mpr hψ) _))).ne'
    hpa.symm

/-- The squared overlap of nonorthogonal stabilizer states is the size of
their common stabilizer divided by the Hilbert-space dimension. -/
theorem stabilizer_overlap_cardinality {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    {L K : Submodule Trit (PauliLabel n)} (hL : IsIsotropic L) (hK : IsIsotropic K)
    (hLd : Module.finrank Trit L = n) (hKd : Module.finrank Trit K = n)
    {a : L → ℂ} {b : K → ℂ} (φ ψ : StateVector n 3) (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hφs : φ ∈ weylSector ζ L a) (hψs : ψ ∈ weylSector ζ K b)
    (hinner : ⟪φ,ψ⟫_ℂ ≠ 0) :
    (3 : ℝ)^n * ‖⟪φ,ψ⟫_ℂ‖^2 = (3 : ℝ)^Module.finrank Trit (L ⊓ K : Submodule Trit (PauliLabel n)) := by
  classical
  let S : Submodule Trit (PauliLabel n) := L ⊓ K
  let f (u : PauliLabel n) := expectation φ (weylMatrix ζ u) * star (expectation ψ (weylMatrix ζ u))
  have hf (u : PauliLabel n) : f u = if u ∈ S then 1 else 0 := by
    by_cases hu : u ∈ L
    · by_cases hk : u ∈ K
      · have hc := inner_weyl_eigenvectors_factor hζ.pow_eq_one u φ ψ
          (mem_weylSector.mp hφs ⟨u,hu⟩) (mem_weylSector.mp hψs ⟨u,hk⟩) hinner
        have h := congrArg star hc
        change star (star (a ⟨u,hu⟩) * b ⟨u,hk⟩) = star (1 : ℂ) at h
        simp only [star_mul, star_star, star_one] at h
        dsimp only [f]
        rw [if_pos (show u ∈ S from ⟨hu,hk⟩), weyl_expectation_sector_eigenvalue φ hφ hφs ⟨u,hu⟩,
          weyl_expectation_sector_eigenvalue ψ hψ hψs ⟨u,hk⟩]
        exact (mul_comm _ _).trans h
      · simp only [f, if_neg (show u ∉ S from fun h => hk h.2),
          weyl_expectation_zero_outside_maximal hζ hK hKd ψ hψ hψs hk, star_zero, mul_zero]
    · simp only [f, if_neg (show u ∉ S from fun h => hu h.1),
        weyl_expectation_zero_outside_maximal hζ hL hLd φ hφ hφs hu, zero_mul]
  have hn : (∑ u, f u) = (3 : ℂ)^Module.finrank Trit S := by
    simp only [hf, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    let inst : Fintype S := Fintype.ofFinite S
    have hc : ((univ : Finset (PauliLabel n)).filter (· ∈ S)).card = 3^Module.finrank Trit S := by
      rw [← Fintype.card_subtype (· ∈ S), Module.card_eq_pow_finrank (K := Trit), ZMod.card]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  have h := weyl_cross_expectation_parseval hζ φ ψ
  change (∑ u, f u) = _ at h
  rw [hn] at h
  have hcard : Fintype.card (Config n 3) = 3^n := by simp [Config]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h
  exact_mod_cast h.symm

end AME113Results
