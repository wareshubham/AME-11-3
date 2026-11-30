import AME113Results.QutritParallelMatching
import AME113Results.QutritRaySeparation
import AME113Results.HammingRayPropagation
import AME113Results.TernaryLatinAffine

/-! Quantum Latin rays on five ternary coordinates round to an actual affine array. -/

namespace AME113Results.QutritLatinAssignment

open QutritTopRay QutritRayGeometry QutritLineRounding QutritParallelMatching
open QutritRaySeparation HammingRayPropagation Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

abbrev String5 := Fin 5 → Fin 3
abbrev String4 := Fin 4 → Fin 3

theorem cons_update_zero (x : String4) (a : Fin 3) :
    Function.update (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) 0 x) 0 a = Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- Pair overlaps are controlled on any coordinate line, without choosing an ordering. -/
theorem array_overlap (u : String5 → QutritVector) (v : ℝ)
    (hline : ∀ x i, ‖(∑ a : Fin 3, ray (u (Function.update x i a)))-1‖ ≤ v)
    (x y : String5) (i : Fin 5) (hxy : ∀ j, j ≠ i → x j = y j)
    (hne : x i ≠ y i) : ‖⟪u x,u y⟫_ℂ‖ ≤ v := by
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hy : Function.update x i (y i) = y := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · simp [hji,hxy j hji]
  have h := line_overlap_bound (fun a => u (Function.update x i a)) v (hline x i) (x i) (y i) hne
  simpa only [hx,hy] using h

/-- All rays admit one common basis assignment within `49 v`; the assignment
is injective on every coordinate line and hence is a ternary Latin array. -/
theorem exists_latin_assignment (u : String5 → QutritVector) (v : ℝ)
    (hu : ∀ x, ‖u x‖ = 1) (hv : 0 ≤ v) (hsmall : v ≤ 1/1000)
    (hsep : (98*v)^2+v^2 < 1)
    (hline : ∀ x i, ‖(∑ a : Fin 3, ray (u (Function.update x i a)))-1‖ ≤ v) :
    ∃ (U : Matrix.unitaryGroup (Fin 3) ℂ) (f : String5 → Fin 3),
      (∀ x, ‖ray (u x)-ray (act (U : QutritMatrix) (basisVector (f x)))‖ ≤ 49*v) ∧
      (∀ x i, Function.Injective (fun a : Fin 3 => f (Function.update x i a))) := by
  let R : String4 → Fin 3 → QutritMatrix := fun x a => ray (u (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a x))
  have hrows (x : String4) : ‖(∑ a, ray (u (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a x)))-1‖ ≤ v := by
    simpa only [cons_update_zero] using hline (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) 0 x) 0
  obtain ⟨U,hU⟩ := line_polar_rounding (fun a => u (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a (fun _ => 0))) v
    (fun a => hu _) hv (by linarith) (hrows (fun _ => 0))
  let E : Fin 3 → QutritMatrix := fun a => ray (act (U : QutritMatrix) (basisVector a))
  have hbase (a : Fin 3) : ‖R (fun _ => 0) a-E a‖ ≤ v := (hU a).2
  have hstep (x y : String4) (i : Fin 4) (hxy : ∀ j, j ≠ i → x j = y j) :
      ∃ σ : Equiv.Perm (Fin 3), ∀ a, ‖R x a-R y (σ a)‖ ≤ 12*v := by
    by_cases hi : x i = y i
    · have he : x = y := by
        funext j
        by_cases hji : j = i
        · simpa [hji] using hi
        · exact hxy j hji
      subst y
      exact ⟨Equiv.refl _,fun a => by simp; positivity⟩
    have hc (a : Fin 3) : ‖⟪u (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a y),u (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a x)⟫_ℂ‖ ≤ v := by
      apply array_overlap u v hline (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a y) (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a x) i.succ
      · intro j
        refine Fin.cases (fun _ => rfl) (fun k hki => ?_) j
        ·
          simp only [Fin.cons_succ]
          exact (hxy k (fun he => hki (congrArg Fin.succ he))).symm
      · simpa only [Fin.cons_succ] using Ne.symm hi
    exact parallel_line_matching (fun a => u (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a y)) (fun a => u (Fin.cons (n := 4) (α := fun _ : Fin 5 => Fin 3) a x)) v
      (fun a => hu _) (fun a => hu _) hv hsmall (hrows y) (hrows x) hc
  obtain ⟨label,hlabel⟩ := global_ray_assignment R E (fun _ => 0) v hv hbase hstep
  let f : String5 → Fin 3 := fun x => label (Fin.tail x) (x 0)
  have hnear (x : String5) :
      ‖ray (u x)-ray (act (U : QutritMatrix) (basisVector (f x)))‖ ≤ 49*v := by
    have h := hlabel (Fin.tail x) (x 0)
    simpa only [R,E,Fin.cons_self_tail] using h
  refine ⟨U,f,hnear,?_⟩
  intro x i a b hab
  by_contra hne
  have ho := line_overlap_bound (fun a => u (Function.update x i a)) v (hline x i) a b hne
  have hnA := hnear (Function.update x i a)
  have hnB := hnear (Function.update x i b)
  change f (Function.update x i a) = f (Function.update x i b) at hab
  rw [← hab] at hnB
  apply no_common_near_ray _ _ (hu _) (hu _) _ (49*v) v (by positivity) hv ?_ ho hnA hnB
  nlinarith

/-- The common basis labels satisfy one affine equation, with every slope nonzero. -/
theorem exists_affine_assignment (u : String5 → QutritVector) (v : ℝ)
    (hu : ∀ x, ‖u x‖ = 1) (hv : 0 ≤ v) (hsmall : v ≤ 1/1000)
    (hsep : (98*v)^2+v^2 < 1)
    (hline : ∀ x i, ‖(∑ a : Fin 3, ray (u (Function.update x i a)))-1‖ ≤ v) :
    ∃ (U : Matrix.unitaryGroup (Fin 3) ℂ) (f : (Fin 5 → Trit) → Trit)
      (a : Fin 5 → Trit), (∀ i, a i ≠ 0) ∧
      (∀ x, f x = f 0+∑ i, a i*x i) ∧
      (∀ x, ‖ray (u x)-ray (act (U : QutritMatrix) (basisVector (f x)))‖ ≤ 49*v) := by
  obtain ⟨U,f,hnear,hlatin⟩ := exists_latin_assignment u v hu hv hsmall hsep hline
  obtain ⟨a,ha,hf⟩ := TernaryLatinAffine.latin_affine f hlatin
  exact ⟨U,f,a,ha,hf,hnear⟩

end
end AME113Results.QutritLatinAssignment
