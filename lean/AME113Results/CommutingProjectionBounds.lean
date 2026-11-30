import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Quantitative bounds for commuting orthogonal projections

The product and its error are actual operators on a Hilbert space.  In
particular, the joint-projector mass bound is proved here rather than supplied
as an extra hypothesis to the stabilizer rounding argument.
-/

namespace AME113Results.CommutingProjectionBounds

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem projection_norm_split {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖x‖^2 = ‖P x‖^2 + ‖x-P x‖^2 := by
  obtain ⟨K, hK, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hP
  simpa only [Submodule.starProjection_orthogonal, sub_apply,
    ContinuousLinearMap.id_apply] using
    Submodule.norm_sq_eq_add_norm_sq_starProjection x K

theorem projection_norm_le {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  obtain ⟨K, hK, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hP
  exact K.norm_starProjection_apply_le x

/-- Squared distance to a composition is bounded by the two individual
squared distances.  Only the outer map must be an orthogonal projection. -/
theorem projection_composition_distance {P : E →L[ℂ] E} (hP : IsStarProjection P)
    (Q : E →L[ℂ] E) (x : E) :
    ‖x - P (Q x)‖^2 ≤ ‖x-P x‖^2 + ‖x-Q x‖^2 := by
  obtain ⟨K, hK, rfl⟩ := isStarProjection_iff_eq_starProjection.mp hP
  have ho : ⟪x-K.starProjection x, K.starProjection (x-Q x)⟫_ℂ = 0 :=
    K.starProjection_inner_eq_zero x _ (K.starProjection_apply_mem _)
  have he : x-K.starProjection (Q x) =
      (x-K.starProjection x) + K.starProjection (x-Q x) := by
    rw [map_sub]
    abel
  have hs : ‖(x-K.starProjection x) + K.starProjection (x-Q x)‖^2 =
      ‖x-K.starProjection x‖^2 + ‖K.starProjection (x-Q x)‖^2 := by
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [he, hs]
  exact add_le_add (le_refl _)
    (pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le _) 2)

/-- The accumulated squared error of a finite product of projections. -/
theorem product_distance (l : List (E →L[ℂ] E))
    (hP : ∀ P ∈ l, IsStarProjection P) (x : E) :
    ‖x-l.prod x‖^2 ≤ (l.map fun P => ‖x-P x‖^2).sum := by
  induction l with
  | nil => simp
  | cons P l ih =>
    have hp := hP P List.mem_cons_self
    have ht : ∀ Q ∈ l, IsStarProjection Q := fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)
    simp only [List.prod_cons, List.map_cons, List.sum_cons, mul_apply_eq_comp]
    exact (projection_composition_distance hp l.prod x).trans
      (add_le_add (le_refl _) (ih ht))

theorem product_isStarProjection (l : List (E →L[ℂ] E))
    (hP : ∀ P ∈ l, IsStarProjection P)
    (hc : ∀ P ∈ l, ∀ Q ∈ l, Commute P Q) : IsStarProjection l.prod := by
  induction l with
  | nil => exact IsStarProjection.one _
  | cons P l ih =>
    have hp := hP P List.mem_cons_self
    have ht : ∀ Q ∈ l, IsStarProjection Q := fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ)
    have hct : ∀ Q ∈ l, ∀ R ∈ l, Commute Q R := fun Q hQ R hR =>
      hc Q (List.mem_cons_of_mem _ hQ) R (List.mem_cons_of_mem _ hR)
    have hcl : Commute P l.prod := Commute.list_prod_right l P fun Q hQ =>
      hc P List.mem_cons_self Q (List.mem_cons_of_mem _ hQ)
    exact hp.mul (ih ht hct) hcl

/-- The commuting-projector union bound, with no normalization assumption. -/
theorem joint_projection_mass (l : List (E →L[ℂ] E))
    (hP : ∀ P ∈ l, IsStarProjection P)
    (hc : ∀ P ∈ l, ∀ Q ∈ l, Commute P Q) (x : E) :
    ‖x‖^2 - (l.map fun P => ‖x-P x‖^2).sum ≤ ‖l.prod x‖^2 := by
  have hs := projection_norm_split (product_isStarProjection l hP hc) x
  have he := product_distance l hP x
  linarith

/-- Uniform individual failure estimates imply the corresponding joint mass
estimate for the actual product projector. -/
theorem joint_projection_mass_uniform (l : List (E →L[ℂ] E))
    (hP : ∀ P ∈ l, IsStarProjection P)
    (hc : ∀ P ∈ l, ∀ Q ∈ l, Commute P Q) (x : E) (a : ℝ)
    (he : ∀ P ∈ l, ‖x-P x‖^2 ≤ a) :
    ‖x‖^2 - l.length*a ≤ ‖l.prod x‖^2 := by
  have hs : (l.map fun P => ‖x-P x‖^2).sum ≤ l.length*a := by
    induction l with
    | nil => simp
    | cons P l ih =>
      have h := he P List.mem_cons_self
      have ht : ∀ Q ∈ l, ‖x-Q x‖^2 ≤ a := fun Q hQ => he Q (List.mem_cons_of_mem _ hQ)
      have hp := ih (fun Q hQ => hP Q (List.mem_cons_of_mem _ hQ))
        (fun Q hQ R hR => hc Q (List.mem_cons_of_mem _ hQ) R (List.mem_cons_of_mem _ hR)) ht
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
  exact (sub_le_sub_left hs _).trans (joint_projection_mass l hP hc x)

end AME113Results.CommutingProjectionBounds
