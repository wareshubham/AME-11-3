import AME113Results.QutritLatinAssignment

/-! Positive quantum Latin blocks round to one affine qutrit parity support. -/

namespace AME113Results.QutritBlockRounding

open QutritTopRay QutritRayGeometry QutritRaySeparation QutritLineRounding
open QutritLatinAssignment Finset
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

def purityDefect (Q : QutritMatrix) : ℝ := 1-(Matrix.trace (Q*Q)).re

theorem sum_injective_le_univ {α β : Type*} [Fintype α] [Fintype β]
    (g : α → β) (hg : Function.Injective g) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ a, f (g a)) ≤ ∑ b, f b := by
  classical
  calc
    _ = ∑ b ∈ univ.image g, f b := by
      rw [sum_image]
      exact fun a _ b _ hab => hg hab
    _ ≤ _ := sum_le_univ_sum_of_nonneg hf

theorem line_deficit_le_total (d : String5 → ℝ) (hd : ∀ x, 0 ≤ d x)
    (x : String5) (i : Fin 5) : (∑ a : Fin 3, d (Function.update x i a)) ≤ ∑ y, d y := by
  apply sum_injective_le_univ _ _ d hd
  intro a b hab
  have h := congrFun hab i
  simpa using h

theorem ray_expectation (u e : QutritVector) :
    (⟪e,act (ray u) e⟫_ℂ).re = ‖⟪u,e⟫_ℂ‖^2 := by
  rw [act_ray,inner_smul_right]
  have hc : ⟪e,u⟫_ℂ = (starRingEnd ℂ) ⟪u,e⟫_ℂ := (inner_conj_symm (𝕜 := ℂ) e u).symm
  rw [hc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

/-- Operator rounding plus ray alignment bounds the lost block probability. -/
theorem block_fidelity_bound (Q : QutritMatrix) (u e : QutritVector)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (d t : ℝ)
    (hd : ‖Q-ray u‖ ≤ d) (ht : ‖ray u-ray e‖ ≤ t) :
    1-(⟪e,act Q e⟫_ℂ).re ≤ d+t^2 := by
  have htrans := transverse_le_ray_distance u e hu he
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hn : ‖⟪e,act (Q-ray u) e⟫_ℂ‖ ≤ d := by
    have h := norm_inner_le_norm (𝕜 := ℂ) e (act (Q-ray u) e)
    rw [he,one_mul] at h
    have ha := act_norm_le (Q-ray u) e
    rw [he,mul_one] at ha
    exact h.trans (ha.trans hd)
  have hr := (abs_le.mp (Complex.abs_re_le_norm ⟪e,act (Q-ray u) e⟫_ℂ)).1
  rw [act_sub_matrix,inner_sub_right,Complex.sub_re,ray_expectation] at hr
  rw [act_sub_matrix,inner_sub_right] at hn
  nlinarith

def basisValue (Q : QutritMatrix) (U : Matrix.unitaryGroup (Fin 3) ℂ) (j : Fin 3) : ℝ :=
  (((U : QutritMatrix)ᴴ*Q*(U : QutritMatrix)) j j).re

theorem basisValue_expectation (Q : QutritMatrix) (U : Matrix.unitaryGroup (Fin 3) ℂ)
    (j : Fin 3) : basisValue Q U j =
      (⟪act (U : QutritMatrix) (basisVector j),act Q (act (U : QutritMatrix) (basisVector j))⟫_ℂ).re := by
  rw [act_inner_adjoint,act_mul,act_mul,inner_basisVector,act_basisVector]
  rfl

/-- The full quantum Latin rounding, including its exact total probability
loss. The hypotheses describe only the actual positive trace-one blocks and
coordinate-line resolutions of identity. -/
theorem exists_affine_block_rounding (Q : String5 → QutritMatrix)
    (hQ : ∀ x, (Q x).PosSemidef) (htrace : ∀ x, Matrix.trace (Q x) = 1)
    (hlines : ∀ x i, (∑ a : Fin 3, Q (Function.update x i a)) = 1)
    (v : ℝ) (hv : 0 ≤ v) (hsmall : v ≤ 1/1000) (hsep : (98*v)^2+v^2 < 1)
    (hloss : (∑ x, purityDefect (Q x)) ≤ v) :
    ∃ (U : Matrix.unitaryGroup (Fin 3) ℂ) (f : (Fin 5 → Trit) → Trit)
      (a : Fin 5 → Trit), (∀ i, a i ≠ 0) ∧
      (∀ x, f x = f 0+∑ i, a i*x i) ∧
      (∑ x : String5, (1-basisValue (Q x) U (f x)))/243 ≤ v/243+(49*v)^2 := by
  have hex (x : String5) := exists_top_ray (Q x) (hQ x) (htrace x)
  choose u hu hround using hex
  have hd (x : String5) : 0 ≤ purityDefect (Q x) := (norm_nonneg _).trans (hround x)
  have hline (x : String5) (i : Fin 5) :
      ‖(∑ a : Fin 3, ray (u (Function.update x i a)))-1‖ ≤ v := by
    have h := rays_sum_error (fun a => Q (Function.update x i a))
      (fun a => u (Function.update x i a)) (fun a => purityDefect (Q (Function.update x i a)))
      (hlines x i) (fun a => hround _)
    exact h.trans ((line_deficit_le_total (fun x => purityDefect (Q x)) hd x i).trans hloss)
  obtain ⟨U,f,a,ha,hf,hnear⟩ := exists_affine_assignment u v hu hv hsmall hsep hline
  refine ⟨U,f,a,ha,hf,?_⟩
  have hp (x : String5) : 1-basisValue (Q x) U (f x) ≤ purityDefect (Q x)+(49*v)^2 := by
    rw [basisValue_expectation]
    apply block_fidelity_bound _ _ _ (hu x) _ _ _ (hround x) (hnear x)
    rw [act_norm_unitary,basisVector_norm]
  have hsum := sum_le_sum (s := (univ : Finset String5)) fun x _ => hp x
  rw [sum_add_distrib] at hsum
  have hcard : Fintype.card String5 = 243 := by simp [String5]
  simp only [sum_const,card_univ,hcard,nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 243)).mpr
  calc
    _ ≤ (∑ x, purityDefect (Q x))+(243 : ℝ)*(49*v)^2 := hsum
    _ ≤ v+243*(49*v)^2 := add_le_add hloss le_rfl
    _ = _ := by ring

end
end AME113Results.QutritBlockRounding
