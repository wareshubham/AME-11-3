import AME113Results.QutritSliceMatching

/-! Exact propagation of finite ray matchings along coordinate changes. -/

namespace AME113Results.HammingRayPropagation

open QutritTopRay Finset
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

variable {ι α : Type*} [DecidableEq ι]

/-- Matchings that cost at most `c` per changed coordinate compose to a
matching costing at most `s.card*c` over a specified set of changes. -/
theorem matching_along_coordinates (R : (ι → α) → Fin 3 → QutritMatrix)
    (c : ℝ) (_hc : 0 ≤ c)
    (hstep : ∀ (x y : ι → α) (i : ι), (∀ j, j ≠ i → x j = y j) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ a, ‖R x a-R y (σ a)‖ ≤ c)
    (s : Finset ι) :
    ∀ x y : ι → α, (∀ j, j ∉ s → x j = y j) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ a, ‖R x a-R y (σ a)‖ ≤ (s.card : ℝ)*c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x y h
    have he : x = y := funext fun j => h j (by simp)
    subst y
    exact ⟨Equiv.refl _,fun a => by simp⟩
  | @insert i s hi ih =>
    intro x y h
    let z := Function.update x i (y i)
    have hxz (j : ι) (hji : j ≠ i) : x j = z j := by simp [z,hji]
    obtain ⟨σ,hσ⟩ := hstep x z i hxz
    have hzy (j : ι) (hj : j ∉ s) : z j = y j := by
      by_cases hji : j = i
      · subst j
        simp [z]
      · rw [← hxz j hji]
        exact h j (by simp [hji,hj])
    obtain ⟨τ,hτ⟩ := ih z y hzy
    refine ⟨σ.trans τ,?_⟩
    intro a
    have hd : ‖R x a-R y (τ (σ a))‖ ≤
        ‖R x a-R z (σ a)‖+‖R z (σ a)-R y (τ (σ a))‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (R x a-R z (σ a)) (R z (σ a)-R y (τ (σ a)))
    have hb := add_le_add (hσ a) (hτ (σ a))
    change ‖R x a-R y (τ (σ a))‖ ≤ _
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    nlinarith

/-- Four-coordinate line labels require at most four local matchings. -/
theorem four_coordinate_matching (R : (Fin 4 → Fin 3) → Fin 3 → QutritMatrix)
    (v : ℝ) (hv : 0 ≤ v)
    (hstep : ∀ (x y : Fin 4 → Fin 3) (i : Fin 4), (∀ j, j ≠ i → x j = y j) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ a, ‖R x a-R y (σ a)‖ ≤ 12*v)
    (x y : Fin 4 → Fin 3) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ a, ‖R x a-R y (σ a)‖ ≤ 48*v := by
  have h := matching_along_coordinates R (12*v) (by positivity) hstep univ x y (by simp)
  obtain ⟨σ,hσ⟩ := h
  refine ⟨σ,?_⟩
  intro a
  have ha := hσ a
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at ha
  nlinarith

/-- An initial orthonormalization cost `v` gives the exact global `49 v` bound. -/
theorem global_ray_assignment (R : (Fin 4 → Fin 3) → Fin 3 → QutritMatrix)
    (E : Fin 3 → QutritMatrix) (x₀ : Fin 4 → Fin 3) (v : ℝ) (hv : 0 ≤ v)
    (hbase : ∀ a, ‖R x₀ a-E a‖ ≤ v)
    (hstep : ∀ (x y : Fin 4 → Fin 3) (i : Fin 4), (∀ j, j ≠ i → x j = y j) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ a, ‖R x a-R y (σ a)‖ ≤ 12*v) :
    ∃ label : (Fin 4 → Fin 3) → Equiv.Perm (Fin 3),
      ∀ x a, ‖R x a-E (label x a)‖ ≤ 49*v := by
  have hm (x : Fin 4 → Fin 3) := four_coordinate_matching R v hv hstep x x₀
  choose label hlabel using hm
  refine ⟨label,?_⟩
  intro x a
  have hd : ‖R x a-E (label x a)‖ ≤
      ‖R x a-R x₀ (label x a)‖+‖R x₀ (label x a)-E (label x a)‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (R x a-R x₀ (label x a)) (R x₀ (label x a)-E (label x a))
  have hb := add_le_add (hlabel x a) (hbase (label x a))
  linarith

end
end AME113Results.HammingRayPropagation
