import AME113Results.PauliSupportRecurrence
import AME113Results.SixSiteCuts

namespace AME113Results.PauliShortening

open Finset ParentWeylSupport

/-- A physical collection of distinct six-cuts represented by words of the
same rank-capped label space has at most159 members. -/
theorem cut_family_card_le {L : Submodule Trit (PauliLabel 11)} (hL : RankCapped L)
    (F : Finset SixSiteCuts.Cut)
    (hF : ∀ B ∈ F, ∃ u ∈ L, labelSupport u = B.val) : F.card ≤ 159 := by
  classical
  have himage : (F.image fun B => B.val) ⊆ weightSixSupports L univ := by
    intro S hS
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hS
    exact (mem_weightSixSupports L univ B.val).mpr
      ⟨subset_univ _,B.property,hF B hB⟩
  have hc := card_le_card himage
  rw [card_image_of_injective F Subtype.val_injective] at hc
  exact hc.trans (actual_eleven_support_bound hL)

end AME113Results.PauliShortening
