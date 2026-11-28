import AME113Results.SupportGap

namespace AME113Results

open scoped BigOperators
open OpenQuantumProblem35

/-- A permutation of sites followed by separate symbol relabelings at those sites. -/
def productRelabel (π : Equiv.Perm (Fin 11)) (σ : Fin 11 → Equiv.Perm (Fin 3)) : Word ≃ Word where
  toFun x i := σ i (x (π i))
  invFun x i := (σ (π.symm i)).symm (x (π.symm i))
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private def relabeledRows (π : Equiv.Perm (Fin 11)) (σ : Fin 11 → Equiv.Perm (Fin 3)) :
    Config 5 3 ≃ Config 5 3 :=
  Equiv.piCongrRight fun i => σ (π.symm (leftIndex (by norm_num : 5 ≤ 11) i))

private def relabeledColumns (π : Equiv.Perm (Fin 11)) (σ : Fin 11 → Equiv.Perm (Fin 3)) :
    Config 6 3 ≃ Config 6 3 :=
  Equiv.piCongrRight fun i => σ (π.symm (rightIndex (by norm_num : 5 ≤ 11) i))

private theorem relabel_split (η π : Equiv.Perm (Fin 11)) (σ : Fin 11 → Equiv.Perm (Fin 3))
    (a : Config 5 3) (z : Config 6 3) :
    productRelabel η σ (AME113.splitEquiv π (a,z)) =
      AME113.splitEquiv (η.trans π)
        (relabeledRows (η.trans π) σ a, relabeledColumns (η.trans π) σ z) := by
  apply (AME113.splitEquiv (η.trans π)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Prod.ext <;> funext i
  · simp [AME113.splitEquiv, productRelabel, relabeledRows, permuteConfig]
  · simp [AME113.splitEquiv, productRelabel, relabeledColumns, permuteConfig]

/-- Hamming equivalence preserves all AME reductions and normalization. -/
theorem isAME_productRelabel {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (η : Equiv.Perm (Fin 11)) (σ : Fin 11 → Equiv.Perm (Fin 3)) :
    IsAME (mkStateVector fun x => ψ (productRelabel η σ x)) := by
  classical
  let φ : StateVector 11 3 := mkStateVector fun x => ψ (productRelabel η σ x)
  change IsAME φ
  constructor
  · have hs : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      change (∑ x : Word, ‖ψ (productRelabel η σ x)‖ ^ 2) = 1
      exact ((productRelabel η σ).sum_comp (fun y => ‖ψ y‖ ^ 2)).trans
        (AME113.sum_normSq_eq_one hψ)
    show ‖φ‖ = 1
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hs)
  · intro π
    apply Matrix.ext
    intro a b
    change ∑ z : Config 6 3, φ (AME113.splitEquiv π (a,z)) *
      star (φ (AME113.splitEquiv π (b,z))) = maximallyMixed 5 3 a b
    simp only [φ, relabel_split, maximallyMixed_apply, card_config]
    have hcols := (relabeledColumns (η.trans π) σ).sum_comp (fun z =>
      ψ (AME113.splitEquiv (η.trans π) (relabeledRows (η.trans π) σ a, z)) *
      star (ψ (AME113.splitEquiv (η.trans π) (relabeledRows (η.trans π) σ b, z))))
    rw [hcols, AME113.ame_entry hψ]
    by_cases h : a = b <;> simp [h]

end AME113Results
