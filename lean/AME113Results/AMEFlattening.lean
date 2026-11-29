import AME113.Marginals
import AME113Results.ProductFibres
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace AME113Results

set_option maxRecDepth 4096

open Finset OpenQuantumProblem35
open scoped BigOperators InnerProductSpace Matrix

private noncomputable def flatScale : ℂ := Real.sqrt 243

private theorem flatScale_sq : flatScale * flatScale = 243 := by
  have h : (Real.sqrt 243)^2 = (243 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold flatScale
  rw [← pow_two, ← Complex.ofReal_pow, h]
  norm_num

private noncomputable def flatColumn (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (a : Config 5 3) : StateVector 6 3 :=
  mkStateVector fun z => flatScale * ψ (AME113.splitEquiv π (a,z))

private theorem flat_columns_orthonormal {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) : Orthonormal ℂ (flatColumn ψ π) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [PiLp.inner_apply]
  change (∑ z, ⟪flatScale * ψ (AME113.splitEquiv π (a,z)),
    flatScale * ψ (AME113.splitEquiv π (b,z))⟫_ℂ) = _
  simp only [RCLike.inner_apply', map_mul]
  have hs : (starRingEnd ℂ) flatScale = flatScale := Complex.conj_ofReal _
  simp only [hs]
  have he (z : Config 6 3) :
      flatScale * (starRingEnd ℂ) (ψ (AME113.splitEquiv π (a,z))) *
        (flatScale * ψ (AME113.splitEquiv π (b,z))) =
      (flatScale * flatScale) *
        (ψ (AME113.splitEquiv π (b,z)) * star (ψ (AME113.splitEquiv π (a,z)))) := by
    change _ = (flatScale * flatScale) *
      (ψ (AME113.splitEquiv π (b,z)) * (starRingEnd ℂ) (ψ (AME113.splitEquiv π (a,z))))
    ring
  simp_rw [he, ← mul_sum, flatScale_sq, AME113.ame_entry hψ]
  by_cases h : a = b <;> simp [h, eq_comm]

/-- The six-by-five flattening, scaled so that its columns form an orthonormal family. -/
noncomputable def ameFlattening (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :
    StateVector 5 3 →L[ℂ] StateVector 6 3 :=
  (Matrix.toEuclideanLin (fun z a => flatScale * ψ (AME113.splitEquiv π (a,z)))).toContinuousLinearMap

theorem ameFlattening_apply (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (u : StateVector 5 3) (z : Config 6 3) :
    ameFlattening ψ π u z = ∑ a, flatScale * ψ (AME113.splitEquiv π (a,z)) * u a := rfl

/-- The flattening depends continuously on the coefficient vector. -/
theorem ameFlattening_continuous (π : Equiv.Perm (Fin 11)) :
    Continuous (fun ψ : StateVector 11 3 => ameFlattening ψ π) := by
  let F : StateVector 11 3 →ₗ[ℂ] (StateVector 5 3 →L[ℂ] StateVector 6 3) :=
    { toFun := fun ψ => ameFlattening ψ π
      map_add' ψ χ := by
        apply ContinuousLinearMap.ext
        intro u
        apply PiLp.ext
        intro z
        change ameFlattening (ψ + χ) π u z =
          ameFlattening ψ π u z + ameFlattening χ π u z
        simp only [ameFlattening_apply, WithLp.ofLp_add, Pi.add_apply, mul_add, add_mul,
          sum_add_distrib]
      map_smul' c ψ := by
        apply ContinuousLinearMap.ext
        intro u
        apply PiLp.ext
        intro z
        change ameFlattening (c • ψ) π u z = c * ameFlattening ψ π u z
        simp only [ameFlattening_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  exact F.continuous_of_finiteDimensional

private theorem ameFlattening_sum (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (u : StateVector 5 3) :
    ameFlattening ψ π u = ∑ a : Config 5 3, u a • flatColumn ψ π a := by
  apply PiLp.ext
  intro z
  change ameFlattening ψ π u z = ((∑ a : Config 5 3, u a • flatColumn ψ π a).ofLp) z
  rw [ameFlattening_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, flatColumn,
    smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The scaled flattening of an AME(11,3) state is an isometry. -/
noncomputable def ameFlatteningIsometry {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) : StateVector 5 3 →ₗᵢ[ℂ] StateVector 6 3 :=
  (ameFlattening ψ π).toLinearMap.isometryOfInner fun u v => by
    change ⟪ameFlattening ψ π u, ameFlattening ψ π v⟫_ℂ = _
    rw [ameFlattening_sum, ameFlattening_sum, (flat_columns_orthonormal hψ π).inner_sum,
      PiLp.inner_apply]
    exact sum_congr rfl fun _ _ => (RCLike.inner_apply' _ _).symm

/-- The range of a six-by-five flattening in the selected cut. -/
noncomputable abbrev ameFlatteningRange (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11)) :=
  (ameFlattening ψ π).toLinearMap.range

private noncomputable def flatteningBasis {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) : OrthonormalBasis (Config 5 3) ℂ (ameFlatteningRange ψ π) :=
  (EuclideanSpace.basisFun (Config 5 3) ℂ).map (ameFlatteningIsometry hψ π).equivRange

private theorem flatteningBasis_apply {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (a : Config 5 3) :
    (flatteningBasis hψ π a : StateVector 6 3) = flatColumn ψ π a := by
  classical
  change ameFlattening ψ π (EuclideanSpace.basisFun (Config 5 3) ℂ a) = _
  rw [ameFlattening_sum, sum_eq_single a]
  · simp
  · intro b _ h
    simp [EuclideanSpace.basisFun_apply, h]
  · simp

private def siteReorder (i : Fin 6) (j : Fin 11) : Fin 11 :=
  ⟨if j.val < 5 then 5+j.val else
    if j.val - 5 = i.val then 10 else if j.val - 5 < i.val then j.val - 5 else j.val - 6, by
      split_ifs <;> omega⟩

private theorem siteReorder_inj : ∀ i : Fin 6, ∀ a b : Fin 11,
    siteReorder i a = siteReorder i b → a = b := by decide +kernel

private noncomputable def moveFibreCut (π : Equiv.Perm (Fin 11)) (i : Fin 6) :
    Equiv.Perm (Fin 11) :=
  π.trans (Equiv.ofBijective (siteReorder i)
    ⟨siteReorder_inj i, Finite.surjective_of_injective (siteReorder_inj i)⟩)

private theorem fibre_split (π : Equiv.Perm (Fin 11)) (i : Fin 6)
    (a r : Config 5 3) (s : Fin 3) :
    AME113.splitEquiv (moveFibreCut π i) (r, Fin.snoc a s) =
      AME113.splitEquiv π (a, Fin.insertNth i s r) := by
  have h (j : Fin 11) :
      combineFirst (n := 11) (d := 3) 5 (by decide) r (Fin.snoc a s) (siteReorder i j) =
      combineFirst (n := 11) (d := 3) 5 (by decide) a (Fin.insertNth i s r) j := by
    fin_cases i <;> fin_cases j <;> rfl
  funext j
  exact h (π j)

private theorem erase_prod_succAbove {M : Type*} [CommMonoid M] (i : Fin 6) (f : Fin 6 → M) :
    (∏ j ∈ univ.erase i, f j) = ∏ j : Fin 5, f (i.succAbove j) := by
  have he : (univ : Finset (Fin 6)).erase i = (univ : Finset (Fin 5)).map i.succAboveEmb := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.coe_succAboveEmb,
      Fin.exists_succAbove_eq_iff]
  rw [he, prod_map]
  rfl

private noncomputable def conjugateRest (v : LocalFactors 6 3) (i : Fin 6) : StateVector 5 3 :=
  mkStateVector fun r => ∏ j : Fin 5, star (v (i.succAbove j) (r j))

private theorem conjugateRest_normSq (v : LocalFactors 6 3) (i : Fin 6)
    (hv : ∀ j, ∑ s, ‖v j s‖^2 = 1) : ‖conjugateRest v i‖^2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ r : Config 5 3, ‖∏ j : Fin 5, star (v (i.succAbove j) (r j))‖^2) = 1
  simp_rw [norm_prod, norm_star, ← prod_pow]
  rw [← Fintype.prod_sum (fun j (s : Fin 3) => ‖v (i.succAbove j) s‖^2)]
  simp only [hv, prod_const_one]

private theorem fibre_column_inner (ψ : StateVector 11 3) (π : Equiv.Perm (Fin 11))
    (v : LocalFactors 6 3) (i : Fin 6) (s : Fin 3) (a : Config 5 3) :
    ⟪productFibreVector v i s, flatColumn ψ π a⟫_ℂ =
      ameFlattening ψ (moveFibreCut π i) (conjugateRest v i) (Fin.snoc a s) := by
  classical
  rw [PiLp.inner_apply, ameFlattening_apply]
  let f (x : Config 6 3) : ℂ :=
    ⟪(if x i = s then ∏ j ∈ univ.erase i, v j (x j) else 0),
      flatScale * ψ (AME113.splitEquiv π (a,x))⟫_ℂ
  change (∑ x : Config 6 3, f x) = _
  rw [← (Fin.insertNthEquiv (fun _ : Fin 6 => Fin 3) i).sum_comp f, Fintype.sum_prod_type]
  rw [sum_eq_single s]
  · apply sum_congr rfl
    intro r _
    change f (Fin.insertNth i s r) =
      flatScale * ψ (AME113.splitEquiv (moveFibreCut π i) (r, Fin.snoc a s)) *
        ∏ j : Fin 5, star (v (i.succAbove j) (r j))
    rw [fibre_split]
    simp only [f, Fin.insertNth_apply_same, if_true, RCLike.inner_apply']
    rw [erase_prod_succAbove]
    simp only [Fin.insertNth_apply_succAbove, map_prod, mul_comm]
    rfl
  · intro t _ ht
    apply sum_eq_zero
    intro r _
    change f (Fin.insertNth i t r) = 0
    simp [f, ht]
  · simp

/-- The one-site projected fibre trace is one for each product vector on
the five retained sites of an AME flattening. -/
theorem ameFlattening_fibre_trace {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (v : LocalFactors 6 3)
    (hv : ∀ j, ∑ s, ‖v j s‖^2 = 1) (i : Fin 6) :
    (∑ s, ‖(ameFlatteningRange ψ π).orthogonalProjectionOnto (productFibreVector v i s)‖^2) = 1 := by
  classical
  let W := ameFlatteningRange ψ π
  let B := flatteningBasis hψ π
  have h (s : Fin 3) : ‖W.orthogonalProjectionOnto (productFibreVector v i s)‖^2 =
      ∑ a : Config 5 3, ‖⟪productFibreVector v i s, flatColumn ψ π a⟫_ℂ‖^2 := by
    rw [← B.sum_sq_norm_inner_right]
    refine sum_congr rfl fun a _ => ?_
    rw [W.inner_orthogonalProjectionOnto_eq_of_mem_left, flatteningBasis_apply]
    rw [← inner_conj_symm, ← Complex.star_def, norm_star]
  let z := ameFlattening ψ (moveFibreCut π i) (conjugateRest v i)
  change (∑ s, ‖W.orthogonalProjectionOnto (productFibreVector v i s)‖^2) = 1
  simp_rw [h, fibre_column_inner]
  change (∑ s : Fin 3, ∑ a : Config 5 3, ‖z (Fin.snoc a s)‖^2) = 1
  rw [← Fintype.sum_prod_type']
  change (∑ x : Fin 3 × Config 5 3, ‖z ((Fin.snocEquiv (fun _ : Fin 6 => Fin 3)) x)‖^2) = _
  rw [(Fin.snocEquiv (fun _ : Fin 6 => Fin 3)).sum_comp (fun x => ‖z x‖^2)]
  rw [← EuclideanSpace.norm_sq_eq]
  have hn : ‖z‖ = ‖conjugateRest v i‖ :=
    (ameFlatteningIsometry hψ (moveFibreCut π i)).norm_map _
  rw [hn, conjugateRest_normSq v i hv]

/-- In a six-site AME flattening image, contraction against five local
factors of a product ray gives a multiple of its remaining local factor. -/
theorem ameFlattening_radial {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (π : Equiv.Perm (Fin 11)) (v : LocalFactors 6 3)
    (hv : ∀ j, ∑ s, ‖v j s‖^2 = 1)
    (hprod : mkStateVector (productCoefficients v) ∈ ameFlatteningRange ψ π)
    (w : ameFlatteningRange ψ π) (i : Fin 6) :
    ∃ α : ℂ, ∀ s, productSlice (fun j t => star (v j t)) i s (w : StateVector 6 3).ofLp =
      α * v i s :=
  has_radial_product_fibres _ v hv hprod (ameFlattening_fibre_trace hψ π v hv) w i

end AME113Results
