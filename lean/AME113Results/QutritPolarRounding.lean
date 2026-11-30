import AME113Results.QutritTopRay
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Quantitative polar orthonormalization of three actual complex columns. -/

namespace AME113Results.QutritPolarRounding

open QutritTopRay Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

noncomputable section

theorem norm_sub_one_eigenvalues (A : QutritMatrix) (hA : A.IsHermitian) :
    ‖A-1‖ = ‖fun i => (hA.eigenvalues i : ℂ)-1‖ := by
  let U := hA.eigenvectorUnitary
  have hu : (U : QutritMatrix)*(U : QutritMatrix)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hs : A = (U : QutritMatrix)*Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))*(U : QutritMatrix)ᴴ := by
    simpa [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hA.spectral_theorem
  have he : A-1 = (U : QutritMatrix)*Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)-1)*(U : QutritMatrix)ᴴ := by
    rw [show Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)-1) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))-(1 : QutritMatrix) from by
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub]]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu, ← hs]
  rw [he, norm_unitary_conjugate, Matrix.l2_opNorm_diagonal]

/-- The two square Gram matrices have identical deviation norms. -/
theorem gram_norm_difference (A : QutritMatrix) : ‖Aᴴ*A-1‖ = ‖A*Aᴴ-1‖ := by
  let hL := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let hR := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have he : hL.eigenvalues = hR.eigenvalues :=
    (hL.eigenvalues_eq_eigenvalues_iff hR).mpr (Matrix.charpoly_mul_comm Aᴴ A)
  rw [norm_sub_one_eigenvalues _ hL, norm_sub_one_eigenvalues _ hR, he]

/-- A scalar square root changes by at most the original deviation from one. -/
theorem sqrt_deviation_le (x : ℝ) (hx : 0 ≤ x) : |Real.sqrt x-1| ≤ |x-1| := by
  have hs := Real.sq_sqrt hx
  have hp := Real.sqrt_nonneg x
  by_cases h : 1 ≤ Real.sqrt x
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith : 0 ≤ x-1)]
    nlinarith
  · have hn := le_of_lt (lt_of_not_ge h)
    rw [abs_of_nonpos (sub_nonpos.mpr hn), abs_of_nonpos (by nlinarith : x-1 ≤ 0)]
    nlinarith

/-- Polar orthonormalization costs at most the Gram deviation in operator norm. -/
theorem exists_unitary_near (A : QutritMatrix) (v : ℝ) (hv : 0 ≤ v) (hsmall : v < 1)
    (hgram : ‖A*Aᴴ-1‖ ≤ v) :
    ∃ U : Matrix.unitaryGroup (Fin 3) ℂ, ‖A-(U : QutritMatrix)‖ ≤ v := by
  let G := Aᴴ*A
  have hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let ev := hG.isHermitian.eigenvalues
  let V := hG.isHermitian.eigenvectorUnitary
  have hV : (V : QutritMatrix)ᴴ*(V : QutritMatrix) = 1 := Unitary.coe_star_mul_self V
  have hVV : (V : QutritMatrix)*(V : QutritMatrix)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hev (i : Fin 3) : |ev i-1| ≤ v := by
    have hn : ‖fun i => (ev i : ℂ)-1‖ ≤ v := by
      rw [← norm_sub_one_eigenvalues G hG.isHermitian]
      exact (gram_norm_difference A).trans_le hgram
    have hi := (pi_norm_le_iff_of_nonneg hv).mp hn i
    simpa [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hi
  have hpos (i : Fin 3) : 0 < ev i := by
    have h := (abs_le.mp (hev i)).1
    linarith
  have hsqrt (i : Fin 3) : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.2 (hpos i)).ne'
  let D : QutritMatrix := Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ))
  let E : QutritMatrix := Matrix.diagonal (fun i => ((Real.sqrt (ev i) : ℂ)⁻¹))
  let S : QutritMatrix := (V : QutritMatrix)*D*(V : QutritMatrix)ᴴ
  let T : QutritMatrix := (V : QutritMatrix)*E*(V : QutritMatrix)ᴴ
  have hDE : E*D = 1 := by
    dsimp only [E,D]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    have hn (k : Fin 3) : (Real.sqrt (ev k) : ℂ) ≠ 0 := by exact_mod_cast hsqrt k
    by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij, hn]
  have hDD : D*D = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hpos i).le]
  have hD : Dᴴ = D := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    exact Complex.conj_ofReal _
  have hE : Eᴴ = E := by
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext i
    change star ((Real.sqrt (ev i) : ℂ)⁻¹) = (Real.sqrt (ev i) : ℂ)⁻¹
    simp
  have hS : Sᴴ = S := by
    simp only [S,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hD,Matrix.mul_assoc]
  have hT : Tᴴ = T := by
    simp only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hE,Matrix.mul_assoc]
  have hTS : T*S = 1 := by
    calc
      _ = (V : QutritMatrix)*E*((V : QutritMatrix)ᴴ*(V : QutritMatrix))*D*(V : QutritMatrix)ᴴ := by unfold T S; noncomm_ring
      _ = _ := by rw [hV, Matrix.mul_one, Matrix.mul_assoc _ E D, hDE, Matrix.mul_one, hVV]
  have hSS : S*S = G := by
    calc
      _ = (V : QutritMatrix)*D*((V : QutritMatrix)ᴴ*(V : QutritMatrix))*D*(V : QutritMatrix)ᴴ := by unfold S; noncomm_ring
      _ = (V : QutritMatrix)*(D*D)*(V : QutritMatrix)ᴴ := by rw [hV]; noncomm_ring
      _ = G := by
        rw [hDD]
        simpa [V,ev,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hG.isHermitian.spectral_theorem.symm
  have hST : S*T = 1 := by
    have h := congrArg Matrix.conjTranspose hTS
    simpa only [Matrix.conjTranspose_mul,hS,hT,Matrix.conjTranspose_one] using h
  have hW : (A*T)ᴴ*(A*T) = 1 := by
    rw [Matrix.conjTranspose_mul,hT]
    calc
      _ = T*G*T := by unfold G; noncomm_ring
      _ = T*(S*S)*T := by rw [hSS]
      _ = (T*S)*(S*T) := by noncomm_ring
      _ = 1 := by rw [hTS,hST,Matrix.one_mul]
  let U : Matrix.unitaryGroup (Fin 3) ℂ := ⟨A*T,Matrix.mem_unitaryGroup_iff'.mpr hW⟩
  have hA : A = (U : QutritMatrix)*S := by
    change A = A*T*S
    rw [Matrix.mul_assoc,hTS,Matrix.mul_one]
  have hnS : ‖S-1‖ ≤ v := by
    have he : S-1 = (V : QutritMatrix)*Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)-1)*(V : QutritMatrix)ᴴ := by
      rw [show Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)-1) = D-(1 : QutritMatrix) from by
        dsimp only [D]
        rw [← Matrix.diagonal_one, Matrix.diagonal_sub]]
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hVV]
    rw [he,norm_unitary_conjugate,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg hv).mpr
    intro i
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (sqrt_deviation_le (ev i) (hpos i).le).trans (hev i)
  refine ⟨U,?_⟩
  have he : A-(U : QutritMatrix) = (U : QutritMatrix)*(S-1) := by
    rw [Matrix.mul_sub,Matrix.mul_one,← hA]
  rw [he,CStarRing.norm_coe_unitary_mul]
  exact hnS

end
end AME113Results.QutritPolarRounding
