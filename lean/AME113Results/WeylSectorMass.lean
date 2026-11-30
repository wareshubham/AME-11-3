import AME113Results.CubicProjectionDistance

/-!
# Constructing a common Weyl sector with a quantitative mass bound

The input consists of actual phased Weyl operators and their vector errors.
The proof builds the common fixed subspace, derives all eigenvalues on the
linear span of the labels, and constructs its finite product projector.
-/

namespace AME113Results.WeylSectorMass

open OpenQuantumProblem35 CubicProjectionDistance Finset
open scoped BigOperators Matrix InnerProductSpace

noncomputable section

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {n r : ℕ}

def phasedWeyl (ζ : ℂ) (c : Trit) (w : PauliLabel n) : Mat n :=
  ternaryCharacter ζ c • weylMatrix ζ w

theorem phasedWeyl_cube {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) (w : PauliLabel n) :
    phasedWeyl ζ c w ^ 3 = 1 := by
  rw [phasedWeyl,smul_pow,ternaryCharacter_cube hζ,weyl_pow_three hζ,one_smul]

theorem phasedWeyl_unitary {ζ : ℂ} (hζ : ζ^3 = 1) (c : Trit) (w : PauliLabel n) :
    (phasedWeyl ζ c w)ᴴ * phasedWeyl ζ c w = 1 := by
  rw [phasedWeyl,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    weyl_conjTranspose_mul_self hζ,smul_smul,ternaryCharacter_star hζ,
    ← ternaryCharacter_add hζ,neg_add_cancel,ternaryCharacter_zero,one_smul]

theorem phasedWeyl_commute {ζ : ℂ} (hζ : ζ^3 = 1) (a b : Trit)
    {u v : PauliLabel n} (h : commutation u v = 0) :
    Commute (phasedWeyl ζ a u) (phasedWeyl ζ b v) := by
  have hw : weylMatrix ζ u * weylMatrix ζ v = weylMatrix ζ v * weylMatrix ζ u := by
    rw [weyl_commutation hζ u v,h,neg_zero,ternaryCharacter_zero,one_smul]
  change phasedWeyl ζ a u * phasedWeyl ζ b v = phasedWeyl ζ b v * phasedWeyl ζ a u
  simp only [phasedWeyl,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [hw,mul_comm (ternaryCharacter ζ a)]

def fixedSpace (G : Fin r → Mat n) : Submodule ℂ (StateVector n 3) where
  carrier := {φ | ∀ i, matrixAct (G i) φ = φ}
  zero_mem' i := matrixAct_zero_vector (G i)
  add_mem' hφ hχ i := by rw [matrixAct_add,hφ i,hχ i]
  smul_mem' a _ hφ i := by rw [matrixAct_smul,hφ i]

def ScalarOn (S : Submodule ℂ (StateVector n 3)) (M : Mat n) : Prop :=
  ∃ c : ℂ, ∀ φ ∈ S, matrixAct M φ = c • φ

theorem scalarOn_one (S : Submodule ℂ (StateVector n 3)) : ScalarOn S (1 : Mat n) :=
  ⟨1,fun φ _ => (matrixAct_one φ).trans (one_smul ℂ φ).symm⟩

theorem scalarOn_mul {S : Submodule ℂ (StateVector n 3)} {A B : Mat n}
    (hA : ScalarOn S A) (hB : ScalarOn S B) : ScalarOn S (A*B) := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  refine ⟨b*a,fun φ hφ => ?_⟩
  rw [← matrixAct_mul,hb φ hφ,matrixAct_smul,ha φ hφ,smul_smul]

theorem scalarOn_smul {S : Submodule ℂ (StateVector n 3)} {A : Mat n}
    (c : ℂ) (hA : ScalarOn S A) : ScalarOn S (c • A) := by
  obtain ⟨a,ha⟩ := hA
  refine ⟨c*a,fun φ hφ => ?_⟩
  rw [matrixAct_matrix_smul,ha φ hφ,smul_smul]

theorem scalarOn_pow {S : Submodule ℂ (StateVector n 3)} {A : Mat n}
    (hA : ScalarOn S A) (k : ℕ) : ScalarOn S (A^k) := by
  induction k with
  | zero => simpa only [pow_zero] using scalarOn_one S
  | succ k ih => simpa only [pow_succ] using scalarOn_mul ih hA

theorem scalarOn_weyl_generator {ζ : ℂ} (hζ : ζ^3 = 1)
    (w : Fin r → PauliLabel n) (c : Fin r → Trit) (i : Fin r) :
    ScalarOn (fixedSpace (fun j => phasedWeyl ζ (c j) (w j))) (weylMatrix ζ (w i)) := by
  refine ⟨ternaryCharacter ζ (-c i),fun φ hφ => ?_⟩
  have h := hφ i
  change matrixAct (ternaryCharacter ζ (c i) • weylMatrix ζ (w i)) φ = φ at h
  have hh := congrArg (fun v : StateVector n 3 => ternaryCharacter ζ (-c i) • v) h
  rw [matrixAct_matrix_smul,smul_smul,← ternaryCharacter_add hζ,
    neg_add_cancel,ternaryCharacter_zero,one_smul] at hh
  exact hh

theorem scalarOn_symmetric_span {ζ : ℂ} (hζ : ζ^3 = 1)
    (w : Fin r → PauliLabel n) (c : Fin r → Trit)
    (hiso : IsIsotropic (Submodule.span Trit (Set.range w)))
    (u : PauliLabel n) (hu : u ∈ Submodule.span Trit (Set.range w)) :
    ScalarOn (fixedSpace (fun j => phasedWeyl ζ (c j) (w j))) (symmetricWeyl ζ u) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact scalarOn_smul _ (scalarOn_weyl_generator hζ w c i)
  | zero => rw [symmetricWeyl_zero]; exact scalarOn_one _
  | add u v hu hv ihu ihv =>
    rw [← symmetricWeyl_mul_of_commutation_zero hζ (hiso u hu v hv)]
    exact scalarOn_mul ihu ihv
  | smul a u hu ihu =>
    have hp := symmetricWeyl_pow hζ u a.val
    rw [ZMod.natCast_zmod_val] at hp
    rw [← hp]
    exact scalarOn_pow ihu a.val

theorem exists_sector_containing_fixed {ζ : ℂ} (hζ : ζ^3 = 1)
    (w : Fin r → PauliLabel n) (c : Fin r → Trit)
    (hiso : IsIsotropic (Submodule.span Trit (Set.range w))) :
    ∃ eigenvalue : Submodule.span Trit (Set.range w) → ℂ,
      fixedSpace (fun i => phasedWeyl ζ (c i) (w i)) ≤
        weylSector ζ (Submodule.span Trit (Set.range w)) eigenvalue := by
  let S := fixedSpace (fun i => phasedWeyl ζ (c i) (w i))
  have hw (u : Submodule.span Trit (Set.range w)) : ScalarOn S (weylMatrix ζ u.val) := by
    have h := scalarOn_smul (ternaryCharacter ζ (weylProductPhase u.val u.val))
      (scalarOn_symmetric_span hζ w c hiso u.val u.property)
    simpa only [symmetricWeyl,smul_smul,← ternaryCharacter_add hζ,
      add_neg_cancel,ternaryCharacter_zero,one_smul] using h
  choose eigenvalue he using hw
  refine ⟨eigenvalue,fun φ hφ => ?_⟩
  exact fun u => he u φ hφ

theorem span_isIsotropic_of_pairwise (w : Fin r → PauliLabel n)
    (h : ∀ i j, commutation (w i) (w j) = 0) :
    IsIsotropic (Submodule.span Trit (Set.range w)) := by
  let L := Submodule.span Trit (Set.range w)
  have hr (i : Fin r) : L ≤ ((pauliForm n) (w i)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h i j
  intro u hu v hv
  have hl : L ≤ ((pauliForm n).flip v).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hr i hv
  exact hl hu

theorem sector_mass_from_generators {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3)
    (w : Fin r → PauliLabel n) (c : Fin r → Trit)
    (hcomm : ∀ i j, commutation (w i) (w j) = 0)
    (ψ : StateVector n 3) (hψ : ‖ψ‖ = 1) (ξ : ℝ)
    (herr : ∀ i, ‖matrixAct (phasedWeyl ζ (c i) (w i)) ψ-ψ‖^2 ≤ ξ^2) :
    ∃ eigenvalue : Submodule.span Trit (Set.range w) → ℂ,
      1-(r : ℝ)*ξ^2/3 ≤
        ‖(weylSector ζ (Submodule.span Trit (Set.range w)) eigenvalue).starProjection ψ‖^2 := by
  classical
  let G : Fin r → Mat n := fun i => phasedWeyl ζ (c i) (w i)
  let P : Fin r → Mat n := fun i => cyclicAverage (G i)
  let Q : Mat n := (List.ofFn P).prod
  let l : List (StateVector n 3 →L[ℂ] StateVector n 3) :=
    List.ofFn fun i => (Matrix.toEuclideanCLM (n := Config n 3) (𝕜 := ℂ)) (P i)
  have hG3 (i : Fin r) : G i^3 = 1 := phasedWeyl_cube hζ.pow_eq_one _ _
  have hGU (i : Fin r) : (G i)ᴴ*G i = 1 := phasedWeyl_unitary hζ.pow_eq_one _ _
  have hGP (i j : Fin r) : Commute (G i) (P j) :=
    average_commute (phasedWeyl_commute hζ.pow_eq_one (c i) (c j) (hcomm i j))
  have hQfixed (i : Fin r) : G i*Q=Q := by
    apply fixed_list_prod
    · intro R hR
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hR
      exact hGP i j
    · exact ⟨P i,List.mem_ofFn.mpr ⟨i,rfl⟩,cyclicAverage_fixed (G i) (hG3 i)⟩
  have hQmem : matrixAct Q ψ ∈ fixedSpace G := by
    intro i
    rw [matrixAct_mul,hQfixed]
  have hPclm : ∀ R ∈ l, IsStarProjection R := by
    intro R hR
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
    exact average_clm_isStarProjection (G i) (hG3 i) (hGU i)
  have hPe : ∀ R ∈ l, ‖ψ-R ψ‖^2 ≤ ξ^2/3 := by
    intro R hR
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
    change ‖ψ-matrixAct (P i) ψ‖^2 ≤ ξ^2/3
    rw [average_distance (G i) (hG3 i) (hGU i)]
    exact div_le_div_of_nonneg_right (herr i) (by norm_num)
  have hl : l.prod = (Matrix.toEuclideanCLM (n := Config n 3) (𝕜 := ℂ)) Q := by
    simpa only [l,Q,List.map_ofFn,Function.comp_def] using
      (map_list_prod (Matrix.toEuclideanCLM (n := Config n 3) (𝕜 := ℂ)) (List.ofFn P)).symm
  have hdist : ‖ψ-matrixAct Q ψ‖^2 ≤ (r : ℝ)*ξ^2/3 := by
    have hd := (CommutingProjectionBounds.product_distance l hPclm ψ).trans
      (list_sum_bound l (fun R => ‖ψ-R ψ‖^2) (ξ^2/3) hPe)
    rw [hl] at hd
    change ‖ψ-matrixAct Q ψ‖^2 ≤ l.length*(ξ^2/3) at hd
    calc
      _ ≤ l.length*(ξ^2/3) := hd
      _ = (r : ℝ)*ξ^2/3 := by rw [show l.length=r by simp [l]]; ring
  obtain ⟨eigenvalue,hin⟩ := exists_sector_containing_fixed hζ.pow_eq_one w c
    (span_isIsotropic_of_pairwise w hcomm)
  let S := weylSector ζ (Submodule.span Trit (Set.range w)) eigenvalue
  have hmem : matrixAct Q ψ ∈ S := hin hQmem
  have hminsq := projection_distance_le S ψ (matrixAct Q ψ) hmem
  have hsplit := weylSector_projection_norm_split (ζ := ζ) eigenvalue ψ
  dsimp only at hsplit
  change ‖S.starProjection ψ‖^2 + ‖ψ-S.starProjection ψ‖^2 = ‖ψ‖^2 at hsplit
  rw [hψ] at hsplit
  refine ⟨eigenvalue,?_⟩
  change 1-(r : ℝ)*ξ^2/3 ≤ ‖S.starProjection ψ‖^2
  nlinarith

end
end AME113Results.WeylSectorMass
