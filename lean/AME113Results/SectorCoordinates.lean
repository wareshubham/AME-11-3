import AME113Results.SectorDephasing
import AME113Results.SymplecticCoordinates

namespace AME113Results

/-- A codimension-two isotropic Pauli space admits additive physical
representatives of the two-qutrit logical labels with their standard pairing. -/
theorem two_qutrit_sector_coordinates {n : ℕ}
    (L : Submodule Trit (PauliLabel n)) (hL : IsIsotropic L)
    (hd : Module.finrank Trit L + 2 = n) :
    ∃ rep : PauliLabel 2 →ₗ[Trit] pauliCentralizer L,
    ∃ e : (L × PauliLabel 2) ≃ pauliCentralizer L,
      (∀ a u, (e (a,u)).val = (rep u).val + a.val) ∧
      (∀ u v, commutation (rep u).val (rep v).val = commutation u v) := by
  classical
  let C := pauliCentralizer L
  let A := L.comap C.subtype
  let eA := Submodule.comapSubtypeEquivOfLe (le_pauliCentralizer hL)
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl A
  let D := (pauliForm n).restrict C
  let B := D.restrict W
  let eW := A.prodEquivOfIsCompl W hcompl
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A W
  rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, eA.finrank_eq,
    finrank_pauliCentralizer] at hdim
  have hW : Module.finrank Trit W = 4 := by omega
  have hBAlt : B.IsAlt := fun u => pauliForm_isAlt n u.val.val
  have hzeroA (a : A) (v : C) : D v a.val = 0 :=
    mem_pauliCentralizer.mp v.property a.val.val a.property
  have hnon (u : W) (hu : ∀ w, B u w = 0) : u = 0 := by
    have hall (v : C) : D u.val v = 0 := by
      obtain ⟨⟨a,w⟩, rfl⟩ := eW.surjective v
      change D u.val (a.val + w.val) = 0
      rw [map_add, hzeroA a u.val, zero_add]
      exact hu w
    have hmemC : u.val.val ∈ pauliCentralizer C := by
      apply mem_pauliCentralizer.mpr
      intro v hv
      exact hall ⟨v,hv⟩
    rw [pauliCentralizer_twice] at hmemC
    have hmem : u.val ∈ A := hmemC
    have hz := Submodule.disjoint_def.mp hcompl.disjoint u.val hmem u.property
    exact Subtype.ext hz
  have hB : B.Nondegenerate := ⟨hnon, fun u h => hnon u fun w => hBAlt.isRefl w u (h w)⟩
  obtain ⟨E, hE⟩ := exists_two_qutrit_symplectic_coordinates B hB hBAlt hW
  let rep : PauliLabel 2 →ₗ[Trit] C := W.subtype.comp E.toLinearMap
  let e := ((eA.symm.prodCongr E).trans eW).toEquiv
  refine ⟨rep, e, ?_, hE⟩
  intro a u
  change a.val + (rep u).val = (rep u).val + a.val
  exact add_comm _ _

end AME113Results
