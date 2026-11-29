import AME113Results.Pauli
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace AME113Results

open LinearMap

private theorem exists_symplectic_plane {V : Type*} [AddCommGroup V] [Module Trit V]
    [FiniteDimensional Trit V] (B : LinearMap.BilinForm Trit V) (hB : B.Nondegenerate) (hAlt : B.IsAlt)
    (hd : 0 < Module.finrank Trit V) :
    ∃ f : Trit × Trit →ₗ[Trit] V, Function.Injective f ∧
      ∀ x y, B (f x) (f y) = x.1*y.2 - x.2*y.1 := by
  obtain ⟨e, he⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hd
  have hw : ∃ w : V, B e w ≠ 0 := by
    by_contra h
    push Not at h
    exact he (hB.1 e h)
  obtain ⟨w, hw⟩ := hw
  let f := (B e w)⁻¹ • w
  have hef : B e f = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  have hfe : B f e = -1 := by rw [← hAlt.neg_eq e f, hef]
  let E : Trit × Trit →ₗ[Trit] V :=
    { toFun := fun p => p.1 • e + p.2 • f
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro a x; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        smul_add, mul_smul, RingHom.id_apply] }
  have hE (x y : Trit × Trit) : B (E x) (E y) = x.1*y.2 - x.2*y.1 := by
    change B (x.1 • e + x.2 • f) (y.1 • e + y.2 • f) = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hef, hfe, hAlt.self_eq_zero]
    ring
  refine ⟨E, ?_, hE⟩
  intro x y hxy
  have h₁ : B (E x) (E (0,1)) = B (E y) (E (0,1)) := congrArg (fun v => B v (E (0,1))) hxy
  have h₂ : B (E x) (E (1,0)) = B (E y) (E (1,0)) := congrArg (fun v => B v (E (1,0))) hxy
  rw [hE, hE] at h₁ h₂
  exact Prod.ext (by simpa using h₁) (by simpa using h₂)

/-- A nondegenerate alternating four-dimensional ternary space has the
standard two-qutrit commutation coordinates. -/
theorem exists_two_qutrit_symplectic_coordinates {V : Type*} [AddCommGroup V] [Module Trit V]
    [FiniteDimensional Trit V] (B : LinearMap.BilinForm Trit V) (hB : B.Nondegenerate) (hAlt : B.IsAlt)
    (hd : Module.finrank Trit V = 4) :
    ∃ e : PauliLabel 2 ≃ₗ[Trit] V, ∀ u v, B (e u) (e v) = commutation u v := by
  have hpos : 0 < Module.finrank Trit V := by omega
  obtain ⟨E, hEinj, hE⟩ := exists_symplectic_plane B hB hAlt hpos
  let W := E.range
  let N := B.orthogonal W
  let eW := LinearEquiv.ofInjective E hEinj
  have hdW : Module.finrank Trit W = 2 := by
    rw [← eW.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hdN : Module.finrank Trit N = 2 := by
    rw [B.finrank_orthogonal hB W, hd, hdW]
  have hDisj : Disjoint W N := by
    rw [Submodule.disjoint_def]
    rintro v ⟨p, rfl⟩ hn
    have h₁ : B (E (0,1)) (E p) = 0 := hn _ ⟨(0,1), rfl⟩
    have h₂ : B (E (1,0)) (E p) = 0 := hn _ ⟨(1,0), rfl⟩
    rw [hE] at h₁ h₂
    have hp : p = 0 := Prod.ext (by simpa using h₁) (by simpa using h₂)
    rw [hp, map_zero]
  have hcompl : IsCompl W N := (B.isCompl_orthogonal_iff_disjoint hAlt.isRefl).mpr hDisj
  have hAltN : (B.restrict N).IsAlt := fun v => hAlt v.val
  have hBn : (B.restrict N).Nondegenerate := by
    apply B.nondegenerate_restrict_of_disjoint_orthogonal hAlt.isRefl
    rw [B.orthogonal_orthogonal hB hAlt.isRefl W]
    exact hDisj.symm
  obtain ⟨G, hGinj, hG⟩ := exists_symplectic_plane (B.restrict N) hBn hAltN (by omega)
  let eN : (Trit × Trit) ≃ₗ[Trit] N := LinearEquiv.ofBijective G
    ⟨hGinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_prod, Module.finrank_self, hdN])).mp hGinj⟩
  let F : PauliLabel 2 →ₗ[Trit] (Trit × Trit) × (Trit × Trit) :=
    { toFun := fun u => (u 0, u 1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hFinj : Function.Injective F := by
    intro u v huv
    funext i
    fin_cases i
    · exact congrArg Prod.fst huv
    · exact congrArg Prod.snd huv
  let eF := LinearEquiv.ofBijective F ⟨hFinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_pauliLabel, Module.finrank_prod, Module.finrank_prod, Module.finrank_self])).mp hFinj⟩
  refine ⟨eF.trans ((eW.prodCongr eN).trans (W.prodEquivOfIsCompl N hcompl)), ?_⟩
  intro u v
  change B (E (u 0) + (G (u 1)).val) (E (v 0) + (G (v 1)).val) = _
  have hzero (a b : Trit × Trit) : B (E a) (G b).val = 0 := (G b).property _ ⟨a, rfl⟩
  change ∀ x y, B (G x).val (G y).val = x.1*y.2 - x.2*y.1 at hG
  simp only [map_add, LinearMap.add_apply, hzero, hAlt.isRefl _ _ (hzero _ _), hE, hG,
    add_zero, zero_add, commutation, Fin.sum_univ_two]

end AME113Results
