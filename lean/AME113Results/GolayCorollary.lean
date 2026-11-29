import AME113Results.Relabel
import AME113Results.ProductBases
import AME113.GolayMain

namespace AME113Results

open OpenQuantumProblem35

/-- Delsarte–Goethals uniqueness at the unrestricted ternary Golay parameters.
The conclusion records the precise Hamming relabeling used below. -/
def DelsarteGoethalsUniqueness : Prop :=
  ∀ S : Set Word, S.ncard = 729 →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 5 ≤ hammingDist x y) →
    ∃ π σ, ∀ x, productRelabel π σ x ∈ S ↔ x ∈ ternaryGolayCode

/-- The earlier Golay exclusion and the real-deficit gap give the 761 lower bound,
using the explicit perfect-code uniqueness premise. -/
theorem ame_11_3_support_ge_761 (hD : DelsarteGoethalsUniqueness)
    {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    761 ≤ {x : Word | ψ x ≠ 0}.ncard := by
  rcases ame_11_3_support_gap hψ with hs | hs
  · exfalso
    obtain ⟨π, σ, he⟩ := hD _ hs (fun x hx y hy hxy =>
      AME113.five_le_hammingDist_of_ncard_eq hψ hs hx hy hxy)
    apply AME113.not_supported_on_golay (isAME_productRelabel hψ π σ)
    intro x hx
    exact (he x).mp hx
  · exact hs

/-- The support lower bound with the same explicit premise, in any local product basis. -/
theorem ame_11_3_product_basis_support_ge_761 (hD : DelsarteGoethalsUniqueness)
    {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (U : Fin 11 → QutritMatrix) (hU : ∀ i, IsQutritUnitary (U i)) :
    761 ≤ {x : Word | productBasisTransform U ψ x ≠ 0}.ncard :=
  ame_11_3_support_ge_761 hD (isAME_productBasisTransform hψ U hU)

/-- Open: an AME(11,3) state can attain the 761-term bound. -/
def ExistsAMEWithSupport761 : Prop :=
  ∃ ψ : StateVector 11 3, IsAME ψ ∧ {x : Word | ψ x ≠ 0}.ncard = 761

end AME113Results
