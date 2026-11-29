import AME113Results.Observables
import AME113Results.ConditionalProjectors
import AME113Results.ProductBases
import AME113Results.WeylMeasurements

/-! The AME marginal identities imply the flagged branch erasure equations. -/

namespace AME113Results

open OpenQuantumProblem35 Finset
open scoped BigOperators Matrix

private lemma productMatrix_ones (n : ℕ) : productMatrix (fun _ : Fin n => (1 : QutritMatrix)) = 1 := by
  classical
  ext x y
  simp only [productMatrix, Matrix.one_apply]
  exact productIndicator x y

private lemma trace_productMatrix {n : ℕ} (O : Fin n → QutritMatrix) :
    Matrix.trace (productMatrix O) = ∏ j, Matrix.trace (O j) := by
  classical
  exact (Fintype.prod_sum (fun j (a : Fin 3) => O j a a)).symm

/-- A product observable with identity tail in a five-site split has the
normalized trace expected from a maximally mixed five-site reduction. -/
theorem expectation_product_of_identity_tail {ψ : StateVector 11 3} (hψ : IsAME ψ)
    (O : Fin 11 → QutritMatrix) (π : Equiv.Perm (Fin 11))
    (hO : ∀ j : Fin 6, O (π.symm (rightIndex (by norm_num : 5 ≤ 11) j)) = 1) :
    expectation ψ (productMatrix O) =
      (243 : ℂ)⁻¹ * ∏ i : Fin 5, Matrix.trace (O (π.symm (leftIndex (by norm_num : 5 ≤ 11) i))) := by
  classical
  let A : Fin 5 → QutritMatrix := fun i => O (π.symm (leftIndex (by norm_num : 5 ≤ 11) i))
  let B : Fin 6 → QutritMatrix := fun j => O (π.symm (rightIndex (by norm_num : 5 ≤ 11) j))
  have hB : B = fun _ => 1 := funext hO
  have he : productMatrix O = embedFive π (productMatrix A) := by
    ext x y
    obtain ⟨⟨a,z⟩,rfl⟩ := (AME113.splitEquiv π).surjective x
    obtain ⟨⟨b,w⟩,rfl⟩ := (AME113.splitEquiv π).surjective y
    rw [productMatrix_factor]
    change productMatrix A a b * productMatrix B z w = _
    rw [hB, productMatrix_ones]
    simp [embedFive, Matrix.one_apply]
  rw [he, expectation_embedFive hψ, trace_productMatrix]

private def flagEquiv : Fin 3 × Config 10 3 ≃ Config 11 3 where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by rcases p with ⟨a,x⟩; simp
  right_inv x := by simp

private lemma flag_sum {R : Type*} [AddCommMonoid R] (f : Config 11 3 → R) :
    ∑ x : Config 11 3, f x = ∑ a : Fin 3, ∑ y : Config 10 3, f (Fin.cons a y) := by
  rw [← Fintype.sum_prod_type', ← flagEquiv.sum_comp]
  rfl

/-- The unscaled branch amplitude matrix for a distinguished first qutrit. -/
noncomputable def branchMatrix (ψ : StateVector 11 3) : Matrix (Config 10 3) (Fin 3) ℂ :=
  fun x a => ψ (Fin.cons a x)

private def flagMatrices (head : QutritMatrix) (tail : Fin 10 → QutritMatrix) :
    Fin 11 → QutritMatrix := Fin.cons head tail

@[simp] private lemma flagMatrices_zero (head : QutritMatrix) (tail : Fin 10 → QutritMatrix) :
    flagMatrices head tail 0 = head := by simp [flagMatrices]

@[simp] private lemma flagMatrices_succ (head : QutritMatrix) (tail : Fin 10 → QutritMatrix)
    (k : Fin 10) : flagMatrices head tail k.succ = tail k := by simp [flagMatrices]

private noncomputable def flagUnit (i j : Fin 3) : QutritMatrix :=
  fun a b => if a = i ∧ b = j then 1 else 0

private lemma flagUnit_trace (i j : Fin 3) :
    Matrix.trace (flagUnit i j) = if i = j then 1 else 0 := by
  classical
  change (∑ a : Fin 3, if a = i ∧ a = j then (1 : ℂ) else 0) = _
  rw [sum_eq_single i]
  · simp
  · intro a _ hai
    simp [hai]
  · simp

private theorem branch_entry (ψ : StateVector 11 3) (O : Fin 10 → QutritMatrix) (i j : Fin 3) :
    expectation ψ (productMatrix (flagMatrices (flagUnit i j) O)) =
      ((branchMatrix ψ)ᴴ * productMatrix O * branchMatrix ψ) i j := by
  classical
  unfold expectation
  rw [flag_sum]
  simp_rw [flag_sum (fun y => star (ψ _) * productMatrix (flagMatrices (flagUnit i j) O) _ y * ψ y)]
  have hfactor (a b : Fin 3) (x y : Config 10 3) :
      productMatrix (flagMatrices (flagUnit i j) O) (Fin.cons a x) (Fin.cons b y) =
      flagUnit i j a b * productMatrix O x y := by
    simp [productMatrix, Fin.prod_univ_succ]
  simp_rw [hfactor]
  rw [sum_eq_single i]
  · apply Eq.trans (b := ∑ x : Config 10 3, ∑ y : Config 10 3,
      star (ψ (Fin.cons i x)) * productMatrix O x y * ψ (Fin.cons j y))
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single j]
      · simp [flagUnit]
      · intro b _ hbj
        simp [flagUnit, hbj]
      · simp
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, branchMatrix, sum_mul]
      rw [sum_comm]
  · intro a _ hai
    simp [flagUnit, hai]
  · simp

private lemma flagUnit_tail (i j : Fin 3) (k : Fin 11) (hk : k ≠ 0) :
    flagMatrices (flagUnit i j) (fun _ : Fin 10 => (1 : QutritMatrix)) k = 1 := by
  refine Fin.cases ?_ (fun t => ?_) k hk
  · exact fun h => (h rfl).elim
  · simp

/-- The unscaled branch vectors have pairwise inner products `δᵢⱼ/3`. -/
theorem branch_isometry {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    (branchMatrix ψ)ᴴ * branchMatrix ψ = (1 / 3 : ℂ) • (1 : QutritMatrix) := by
  classical
  ext i j
  let O : Fin 11 → QutritMatrix := flagMatrices (flagUnit i j) (fun _ : Fin 10 => 1)
  have hTail (l : Fin 6) : O (rightIndex (by norm_num : 5 ≤ 11) l) = 1 := by
    apply flagUnit_tail
    intro h
    have hv := congrArg Fin.val h
    simp [rightIndex] at hv
  have he := expectation_product_of_identity_tail hψ O (Equiv.refl (Fin 11)) hTail
  dsimp [O] at he
  rw [branch_entry, productMatrix_ones, Matrix.mul_one] at he
  rw [he, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.prod_univ_succ]
  have htail (a : Fin 4) : O (leftIndex (by norm_num : 5 ≤ 11) a.succ) = 1 := by
    apply flagUnit_tail
    intro h
    have hv := congrArg Fin.val h
    simp [leftIndex] at hv
  have hprod : (∏ a : Fin 4, Matrix.trace (O (leftIndex (by norm_num : 5 ≤ 11) a.succ))) =
      (3 : ℂ)^4 := by simp [htail]
  change (243 : ℂ)⁻¹ * (Matrix.trace (flagUnit i j) *
    ∏ a : Fin 4, Matrix.trace (O (leftIndex (by norm_num : 5 ≤ 11) a.succ))) = _
  rw [hprod, flagUnit_trace]
  split_ifs <;> norm_num

private lemma localWeyl_identity (ζ : ℂ) : (fun a b => localWeyl ζ (0 : Trit × Trit) a b : QutritMatrix) = (1 : QutritMatrix) := by
  classical
  ext a b
  exact (localWeyl_zero ζ a b).trans Matrix.one_apply.symm

/-- Four-site Pauli erasures vanish between every pair of conditional branches. -/
theorem branch_weyl_compression_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {v : PauliLabel 10}
    (hv : v ≠ 0) (hw : pauliWeight v ≤ 4) :
    (branchMatrix ψ)ᴴ * weylMatrix ζ v * branchMatrix ψ = 0 := by
  classical
  let S : Finset (Fin 10) := univ.filter fun k => v k ≠ 0
  have hS : S.card = pauliWeight v := by
    rw [pauliWeight, show S.card = ∑ _k ∈ S, (1 : ℕ) by simp, show S = _ from rfl, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : v k = 0 <;> simp [h]
  let T₀ : Finset (Fin 11) := insert 0 (S.map (Fin.succEmb 10))
  have hT₀ : T₀.card ≤ 5 := by
    rw [show T₀ = _ from rfl, card_insert_of_notMem (by simp), card_map, hS]
    omega
  obtain ⟨T, hTT, hTc⟩ := Finset.exists_superset_card_eq (s := T₀) (n := 5) hT₀ (by simp)
  obtain ⟨π, hπ⟩ := AME113.exists_perm_of_card_eq_five T hTc
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hkT : k.succ ∈ T := hTT (mem_insert_of_mem (mem_map.mpr
    ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩))
  have h0T : (0 : Fin 11) ∈ T := hTT (mem_insert_self _ _)
  let r : Fin 5 := ⟨(π k.succ).val, (hπ _).2 hkT⟩
  have hr : leftIndex (by norm_num : 5 ≤ 11) r = π k.succ := Fin.ext rfl
  ext i j
  let O : Fin 10 → QutritMatrix := fun a x y => localWeyl ζ (v a) x y
  have hTail (a : Fin 6) :
      flagMatrices (flagUnit i j) O (π.symm (rightIndex (by norm_num : 5 ≤ 11) a)) = 1 := by
    let u := π.symm (rightIndex (by norm_num : 5 ≤ 11) a)
    have hu : u ∉ T := by
      intro h
      have hlt := (hπ u).2 h
      simp [u, rightIndex] at hlt
    change flagMatrices (flagUnit i j) O u = 1
    refine Fin.cases ?_ (fun w => ?_) u hu
    · exact fun hn => (hn h0T).elim
    · intro hn
      have hzero : v w = 0 := by
        by_contra hh
        exact hn (hTT (mem_insert_of_mem (mem_map.mpr
          ⟨w, mem_filter.mpr ⟨mem_univ _, hh⟩, rfl⟩)))
      change flagMatrices (flagUnit i j) O w.succ = (1 : QutritMatrix)
      rw [flagMatrices_succ]
      change (fun x y => localWeyl ζ (v w) x y : QutritMatrix) = (1 : QutritMatrix)
      rw [hzero]
      exact localWeyl_identity ζ
  have he := expectation_product_of_identity_tail hψ (flagMatrices (flagUnit i j) O) π hTail
  rw [branch_entry] at he
  have hlast :
      Matrix.trace (flagMatrices (flagUnit i j) O
        (π.symm (leftIndex (by norm_num : 5 ≤ 11) r))) = 0 := by
    rw [hr, Equiv.symm_apply_apply, flagMatrices_succ]
    exact localWeyl_trace_zero hζ hk
  rw [prod_eq_zero (mem_univ r) hlast, mul_zero] at he
  exact he


/-- Three times the reduction on the ten qutrits opposite the flag. -/
noncomputable def conditionalSchmidtProjector (ψ : StateVector 11 3) :
    Matrix (Config 10 3) (Config 10 3) ℂ :=
  (3 : ℂ) • (branchMatrix ψ * (branchMatrix ψ)ᴴ)

/-- The conditional Schmidt projector is Hermitian, idempotent, and has trace three. -/
theorem conditionalSchmidtProjector_orthogonal {ψ : StateVector 11 3} (hψ : IsAME ψ) :
    IsOrthogonalProjector (conditionalSchmidtProjector ψ) ∧
      Matrix.trace (conditionalSchmidtProjector ψ) = 3 := by
  classical
  let K := branchMatrix ψ
  have hK : Kᴴ * K = (1/3 : ℂ) • (1 : QutritMatrix) := branch_isometry hψ
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [conditionalSchmidtProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  · change ((3 : ℂ) • (K*Kᴴ)) * ((3 : ℂ) • (K*Kᴴ)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul]
    have he : K*Kᴴ*(K*Kᴴ) = K*(Kᴴ*K)*Kᴴ := by simp [Matrix.mul_assoc]
    rw [he, hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp only [smul_smul]
    norm_num [conditionalSchmidtProjector, K]
  · change Matrix.trace ((3 : ℂ) • (K*Kᴴ)) = 3
    rw [Matrix.trace_smul, Matrix.trace_mul_comm, hK, Matrix.trace_smul]
    norm_num

/-- Every nonidentity physical Pauli of weight at most four maps the
conditional Schmidt space into an orthogonal space. -/
theorem conditionalSchmidtProjector_weyl_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {v : PauliLabel 10} (hv : v ≠ 0)
    (hw : pauliWeight v ≤ 4) :
    conditionalSchmidtProjector ψ * weylMatrix ζ v * conditionalSchmidtProjector ψ = 0 := by
  classical
  let K := branchMatrix ψ
  let W := weylMatrix ζ v
  have hK : Kᴴ * W * K = 0 := branch_weyl_compression_zero hψ hζ hv hw
  change (3 : ℂ) • (K*Kᴴ) * W * ((3 : ℂ) • (K*Kᴴ)) = 0
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  have he : K*Kᴴ*W*(K*Kᴴ) = K*(Kᴴ*W*K)*Kᴴ := by simp [Matrix.mul_assoc]
  rw [he, hK]
  simp

/-- The weight-five Pauli trace identity for the conditional projector. -/
theorem conditionalSchmidtProjector_weyl_trace_zero {ψ : StateVector 11 3} (hψ : IsAME ψ)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 3) {v : PauliLabel 10} (hv : v ≠ 0)
    (hw : pauliWeight v ≤ 5) : Matrix.trace (conditionalSchmidtProjector ψ * weylMatrix ζ v) = 0 := by
  classical
  let K := branchMatrix ψ
  let O : Fin 10 → QutritMatrix := fun i => localWeyl ζ (v i)
  let V := productMatrix O
  let w : PauliLabel 11 := Fin.cons 0 v
  have hw0 : w ≠ 0 := by
    intro h
    apply hv
    funext i
    exact congrFun h i.succ
  have hwt : pauliWeight w ≤ 5 := by simpa [pauliWeight, w, Fin.sum_univ_succ] using hw
  have hn := ame_weyl_expectation_zero hψ hζ hw0 hwt
  have hmat : (∑ i : Fin 3, productMatrix (flagMatrices (flagUnit i i) O)) = weylMatrix ζ w := by
    ext x y
    obtain ⟨⟨a,u⟩,rfl⟩ := flagEquiv.surjective x
    obtain ⟨⟨b,t⟩,rfl⟩ := flagEquiv.surjective y
    have hs (i : Fin 3) : productMatrix (flagMatrices (flagUnit i i) O) (Fin.cons a u) (Fin.cons b t) =
        flagUnit i i a b * V u t := by simp [productMatrix, V, Fin.prod_univ_succ]
    have ht' : weylMatrix ζ w (Fin.cons a u) (Fin.cons b t) = localWeyl ζ 0 a b * V u t := by
      unfold weylMatrix
      rw [Fin.prod_univ_succ]
      rfl
    change (∑ i : Fin 3, productMatrix (flagMatrices (flagUnit i i) O)) (Fin.cons a u) (Fin.cons b t) =
      weylMatrix ζ w (Fin.cons a u) (Fin.cons b t)
    simp only [Matrix.sum_apply, hs, ht']
    rw [← sum_mul, localWeyl_zero]
    congr 1
    rw [sum_eq_single a]
    · simp [flagUnit, eq_comm]
    · intro i _ hi
      simp [flagUnit, hi.symm]
    · simp
  have htr : Matrix.trace (Kᴴ*V*K) = expectation ψ (weylMatrix ζ w) := by
    rw [← hmat, expectation_sum]
    change (∑ i : Fin 3, (Kᴴ*V*K) i i) = _
    exact sum_congr rfl fun i _ => (branch_entry ψ O i i).symm
  change Matrix.trace (((3 : ℂ) • (K*Kᴴ))*V) = 0
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm, htr, hn, smul_zero]

end AME113Results
