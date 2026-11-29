import AME113Results.SchmidtErasure
import AME113Results.StabilizerOverlaps
import AME113Results.Relabel
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace AME113Results

open OpenQuantumProblem35
open scoped Matrix InnerProductSpace ComplexOrder

private theorem matrixAct_density {n : ℕ} (G U : StateVector n 3) :
    matrixAct (density G) U = ⟪G,U⟫_ℂ • G := by
  apply PiLp.ext
  intro i
  change ((Matrix.vecMulVec (G : Config n 3 → ℂ) (star (G : Config n 3 → ℂ))) *ᵥ
    (U : Config n 3 → ℂ)) i = _
  rw [Matrix.vecMulVec_mulVec, star_dotProduct_eq_state_inner]
  change G i * ⟪G,U⟫_ℂ = ⟪G,U⟫_ℂ * G i
  exact mul_comm _ _

private theorem trace_density_one {n : ℕ} (G : StateVector n 3) (hG : ‖G‖ = 1) :
    (density G).trace = 1 := by
  rw [density, Matrix.trace_vecMulVec, dotProduct_comm, star_dotProduct_eq_state_inner,
    inner_self_eq_norm_sq_to_K, hG]
  norm_num

private theorem mul_density_of_fixed {n : ℕ} (P : Matrix (Config n 3) (Config n 3) ℂ)
    (G : StateVector n 3) (hG : matrixAct P G = G) : P*density G = density G := by
  rw [density, Matrix.mul_vecMulVec]
  exact congrArg (fun x : StateVector n 3 => Matrix.vecMulVec (x : Config n 3 → ℂ) (star G)) hG

private theorem density_mul_of_fixed {n : ℕ} (P : Matrix (Config n 3) (Config n 3) ℂ)
    (hP : Pᴴ = P) (G : StateVector n 3) (hG : matrixAct P G = G) : density G*P = density G := by
  have h := congrArg Matrix.conjTranspose (mul_density_of_fixed P G hG)
  simpa only [Matrix.conjTranspose_mul, hP, density_adjoint] using h

private theorem density_mul_self {n : ℕ} (G : StateVector n 3) (hG : ‖G‖ = 1) :
    density G*density G = density G := by
  apply mul_density_of_fixed
  rw [matrixAct_density, inner_self_eq_norm_sq_to_K, hG]
  norm_num

private theorem exists_orthogonal_fixed_vector {n : ℕ} (P : Matrix (Config n 3) (Config n 3) ℂ)
    (hP : IsOrthogonalProjector P) (ht : P.trace = 3) (G : StateVector n 3)
    (hG : ‖G‖ = 1) (hfix : matrixAct P G = G) :
    ∃ U : StateVector n 3, U ≠ 0 ∧ matrixAct P U = U ∧ ⟪G,U⟫_ℂ = 0 := by
  classical
  let F := P-density G
  have hF : F ≠ 0 := by
    intro he
    have h : F.trace = 2 := by rw [Matrix.trace_sub, ht, trace_density_one G hG]; norm_num
    simp [he] at h
  have he : ∃ i : Config n 3, F *ᵥ Pi.single i (1 : ℂ) ≠ 0 := by
    by_contra h
    push Not at h
    apply hF
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [h, Matrix.zero_mulVec]
  obtain ⟨i,hi⟩ := he
  let B := mkStateVector (Pi.single i (1 : ℂ))
  let U := matrixAct F B
  have hU : U ≠ 0 := fun h => hi (congrArg (fun x : StateVector n 3 => (x : Config n 3 → ℂ)) h)
  have hPF : P*F = F := by rw [mul_sub, hP.2, mul_density_of_fixed P G hfix]
  have hDF : density G*F = 0 := by
    rw [mul_sub, density_mul_of_fixed P hP.1 G hfix, density_mul_self G hG, sub_self]
  refine ⟨U,hU,?_,?_⟩
  · change matrixAct P (matrixAct F B) = matrixAct F B
    rw [matrixAct_mul, hPF]
  · have h : matrixAct (density G) U = 0 := by
      change matrixAct (density G) (matrixAct F B) = 0
      rw [matrixAct_mul, hDF]
      apply PiLp.ext
      intro i
      exact congrFun (Matrix.zero_mulVec (B : Config n 3 → ℂ)) i
    rw [matrixAct_density] at h
    exact (smul_eq_zero.mp h).resolve_right (fun h0 => by simp [h0] at hG)

private theorem product_eq_density_of_trace_one {n : ℕ} (P Q : Matrix (Config n 3) (Config n 3) ℂ)
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q) (ht : (P*Q).trace = 1)
    (G : StateVector n 3) (hG : ‖G‖ = 1) (hPG : matrixAct P G = G) (hQG : matrixAct Q G = G) :
    Q*P = density G := by
  let F := Q*P-density G
  have hDF : Fᴴ*F = P*Q*P-density G := by
    dsimp [F]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP.1, hQ.1, density_adjoint]
    simp only [sub_mul, mul_sub, density_mul_self G hG]
    have h₁ : P*Q*(Q*P) = P*Q*P := by
      rw [← Matrix.mul_assoc (P*Q) Q P, Matrix.mul_assoc P Q Q, hQ.2]
    have h₂ : density G*(Q*P) = density G := by
      rw [← Matrix.mul_assoc, density_mul_of_fixed Q hQ.1 G hQG, density_mul_of_fixed P hP.1 G hPG]
    have h₃ : P*Q*density G = density G := by
      rw [Matrix.mul_assoc, mul_density_of_fixed Q G hQG, mul_density_of_fixed P G hPG]
    rw [h₁,h₂,h₃]
    abel
  have ht' : (Fᴴ*F).trace = 0 := by
    rw [hDF, Matrix.trace_sub, Matrix.trace_mul_comm (P*Q) P, ← Matrix.mul_assoc, hP.2,
      ht, trace_density_one G hG, sub_self]
  exact sub_eq_zero.mp ((Matrix.trace_conjTranspose_mul_self_eq_zero_iff).mp ht')

private theorem conditional_cyclic_trace_one {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {u : PauliLabel 10} (hu : u ≠ 0) (hw : pauliWeight u ≤ 5)
    (z : ℂ) : (conditionalSchmidtProjector ψ * cyclicAverage (z • weylMatrix ζ u)).trace = 1 := by
  have htr := (conditionalSchmidtProjector_orthogonal hψ).2
  have h1 := conditionalSchmidtProjector_weyl_trace_zero hψ hζ hu hw
  have h2 := conditionalSchmidtProjector_weyl_trace_zero hψ hζ (pauli_double_nonzero hu)
    (by rwa [pauli_double_weight])
  have hz2 : (z • weylMatrix ζ u)^2 =
      (z^2 * ternaryCharacter ζ (weylProductPhase u u)) • weylMatrix ζ (u+u) := by
    rw [smul_pow, pow_two (weylMatrix ζ u), weyl_mul hζ.pow_eq_one, smul_smul]
  rw [cyclicAverage, hz2, Matrix.mul_smul, Matrix.trace_smul, mul_add, mul_add, mul_one,
    Matrix.trace_add, Matrix.trace_add, htr, Matrix.mul_smul, Matrix.trace_smul, h1, smul_zero,
    add_zero, Matrix.mul_smul, Matrix.trace_smul, h2, smul_zero, add_zero]
  norm_num

private theorem conditional_compressed_inner_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {u : PauliLabel 10} (hu : u ≠ 0) (hw : pauliWeight u ≤ 4)
    (G U : StateVector 10 3) (hG : matrixAct (conditionalSchmidtProjector ψ) G = G)
    (hU : matrixAct (conditionalSchmidtProjector ψ) U = U) :
    ⟪U,matrixAct (weylMatrix ζ u) G⟫_ℂ = 0 := by
  let P := conditionalSchmidtProjector ψ
  have hP := (conditionalSchmidtProjector_orthogonal hψ).1.1
  change Pᴴ = P at hP
  have h := congrArg (fun H => ⟪U,matrixAct H G⟫_ℂ) (conditionalSchmidtProjector_weyl_zero hψ hζ hu hw)
  change ⟪U,matrixAct (P*weylMatrix ζ u*P) G⟫_ℂ = ⟪U,matrixAct 0 G⟫_ℂ at h
  rw [← matrixAct_mul, hG, ← matrixAct_mul, ← hP,
    ← matrixAct_inner_adjoint, hU] at h
  have hz : matrixAct (0 : Matrix (Config 10 3) (Config 10 3) ℂ) G = 0 := by
    apply PiLp.ext
    exact congrFun (Matrix.zero_mulVec (G : Config 10 3 → ℂ))
  rwa [hz, inner_zero_right] at h

/-- The ten-site Schmidt space opposite the first qutrit cannot contain
a unit stabilizer state. Danielsen's distance classification is explicit. -/
theorem no_stabilizer_in_conditionalSchmidt (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (L : Submodule Trit (PauliLabel 10)) (hL : IsIsotropic L) (hd : Module.finrank Trit L = 10)
    (c : L → ℂ) (G : StateVector 10 3) (hn : ‖G‖ = 1) (hm : G ∈ weylSector ζ L c) :
    matrixAct (conditionalSchmidtProjector ψ) G ≠ G := by
  intro hPG
  let P := conditionalSchmidtProjector ψ
  obtain ⟨hP,ht⟩ := conditionalSchmidtProjector_orthogonal hψ
  obtain ⟨U,hU,hPU,hGU⟩ := exists_orthogonal_fixed_vector P hP ht G hn hPG
  have hG0 : G ≠ 0 := fun h => by simp [h] at hn
  obtain ⟨T,hT⟩ := exists_nonzero_weyl_transition hζ U G hU hG0
  have hEigenNonzero (w : L) : c w ≠ 0 := by
    have h := weyl_eigenvalue_cube_one hζ.pow_eq_one w.val G hn (weylSector_eigenvector hm w)
    intro hz
    simp [hz] at h
  have h5 (w : PauliLabel 10) (hw : w ∈ L) (hw0 : w ≠ 0) : 5 ≤ pauliWeight w := by
    by_contra h
    have hz := conditional_compressed_inner_zero hψ hζ hw0 (by omega) G G hPG hPG
    rw [← expectation_inner, weyl_expectation_sector_eigenvalue G hn hm ⟨w,hw⟩] at hz
    exact hEigenNonzero ⟨w,hw⟩ hz
  have hMissing (w : PauliLabel 10)
      (hsyn : ∀ p ∈ L, commutation w p = commutation T p) : 5 ≤ pauliWeight w := by
    by_contra h
    have hwL : w-T ∈ L := by
      rw [← pauliCentralizer_eq_of_maximal hL hd, mem_pauliCentralizer]
      intro p hp
      rw [← pauliForm_apply, map_sub, LinearMap.sub_apply, pauliForm_apply, pauliForm_apply,
        hsyn p hp, sub_self]
    let b : L := ⟨w-T,hwL⟩
    have hz : ⟪U,matrixAct (weylMatrix ζ w) G⟫_ℂ = 0 := by
      by_cases hw : w = 0
      · rw [hw, weyl_identity, matrixAct_one]
        exact inner_eq_zero_symm.mp hGU
      · exact conditional_compressed_inner_zero hψ hζ hw (by omega) G U hPG hPU
    have he := weyl_mul hζ.pow_eq_one T b.val
    have hsum : T+b.val = w := add_sub_cancel T w
    rw [hsum] at he
    have hc := congrArg (fun M => ⟪U,matrixAct M G⟫_ℂ) he
    rw [← matrixAct_mul, mem_weylSector.mp hm b, matrixAct_smul, matrixAct_matrix_smul,
      inner_smul_right, inner_smul_right, hz, mul_zero] at hc
    exact (mul_ne_zero (hEigenNonzero b) hT) hc
  obtain ⟨p,hp,hwt,hcomm⟩ := missing_syndrome_has_weight_five_annihilator hD L hd hL h5 T hMissing
  have hp0 : p ≠ 0 := by intro hh; simp [hh, pauliWeight] at hwt
  let z := c ⟨p,hp⟩
  let V := z⁻¹ • weylMatrix ζ p
  let Q := cyclicAverage V
  obtain ⟨hV3,hVU,hVG⟩ := phased_weyl_data hζ.pow_eq_one p hn (weylSector_eigenvector hm ⟨p,hp⟩)
  have hQ : IsOrthogonalProjector Q := ⟨cyclicAverage_selfAdjoint V hV3 hVU, cyclicAverage_idempotent V hV3⟩
  have hQG : matrixAct Q G = G := cyclicAverage_preserves_fixed V G
    (congrArg (fun f : StateVector 10 3 => (f : Config 10 3 → ℂ)) hVG)
  have hQP : Q*P = density G := product_eq_density_of_trace_one P Q hP hQ
    (conditional_cyclic_trace_one hψ hζ hp0 hwt.le z⁻¹) G hn hPG hQG
  have hQU : matrixAct Q U = 0 := by
    rw [← hPU, matrixAct_mul, hQP, matrixAct_density, hGU, zero_smul]
  let F := matrixAct (weylMatrix ζ T) G
  have hVF : matrixAct V F = F := by
    have he := weyl_commutation hζ.pow_eq_one T p
    rw [hcomm, neg_zero, ternaryCharacter_zero, one_smul] at he
    have hc : V*weylMatrix ζ T = weylMatrix ζ T*V := by
      dsimp [V]
      rw [Matrix.smul_mul, Matrix.mul_smul, he]
    dsimp [F]
    rw [matrixAct_mul, hc, ← matrixAct_mul, hVG]
  have hQF : matrixAct Q F = F := cyclicAverage_preserves_fixed V F
    (congrArg (fun f : StateVector 10 3 => (f : Config 10 3 → ℂ)) hVF)
  apply hT
  change ⟪U,F⟫_ℂ = 0
  rw [← hQF, ← hQ.1, ← matrixAct_inner_adjoint, hQU, inner_zero_left]

/-- Relabeling sites lets the conditional obstruction apply to any
distinguished qutrit. -/
theorem no_stabilizer_in_relabelled_conditionalSchmidt (hD : DanielsenDistanceBound)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) (π : Equiv.Perm (Fin 11))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (L : Submodule Trit (PauliLabel 10)) (hL : IsIsotropic L) (hd : Module.finrank Trit L = 10)
    (c : L → ℂ) (G : StateVector 10 3) (hn : ‖G‖ = 1) (hm : G ∈ weylSector ζ L c) :
    let φ := mkStateVector fun x => ψ (productRelabel π (fun _ => Equiv.refl _) x)
    matrixAct (conditionalSchmidtProjector φ) G ≠ G :=
  no_stabilizer_in_conditionalSchmidt hD (isAME_productRelabel hψ π (fun _ => Equiv.refl _))
    hζ L hL hd c G hn hm

end AME113Results
