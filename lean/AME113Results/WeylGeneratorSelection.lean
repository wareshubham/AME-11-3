import AME113Results.ApproximateWeylIsotropy
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Independent generators selected from the original physical family. -/

namespace AME113Results.WeylGeneratorSelection

open Submodule

noncomputable section

/-- The basis labels are members of the original finite physical family;
no new approximate stabilizers have to be inferred by taking products. -/
theorem exists_original_basis {n : ℕ} {ι : Type*} (w : ι → PauliLabel n) :
    ∃ s : Fin (Module.finrank Trit (span Trit (Set.range w))) → ι,
      LinearIndependent Trit (fun i => w (s i)) ∧
      span Trit (Set.range (fun i => w (s i))) = span Trit (Set.range w) := by
  classical
  obtain ⟨f,hmem,hspan,hind⟩ := exists_fun_fin_finrank_span_eq Trit (Set.range w)
  choose s hs using hmem
  have he : (fun i => w (s i)) = f := funext hs
  exact ⟨s,he ▸ hind,he ▸ hspan⟩

/-- If the physical span has rank at least nine, nine original labels can
be selected with their actual rank equal to nine. -/
theorem exists_nine_original {n : ℕ} {ι : Type*} (w : ι → PauliLabel n)
    (hrank : 9 ≤ Module.finrank Trit (span Trit (Set.range w))) :
    ∃ s : Fin 9 → ι,
      Module.finrank Trit (span Trit (Set.range (fun i => w (s i)))) = 9 := by
  obtain ⟨s,hind,_⟩ := exists_original_basis w
  refine ⟨fun i => s (Fin.castLE hrank i),?_⟩
  have h := hind.comp (Fin.castLE hrank) (Fin.castLE_injective hrank)
  simpa only [Function.comp_def,Fintype.card_fin] using finrank_span_eq_card h

end
end AME113Results.WeylGeneratorSelection
