import AME113.GolayCode

/-!
# AME(11,3) states supported on the Golay code: uniform moduli and Hadamard planes

Let `ψ` be an AME(11,3) state whose nonzero amplitudes all lie on the ternary Golay code.

* `normSq_cfg` : every codeword carries weight exactly `1/729` (the max-modulus bound is attained
  everywhere, because the code has `729` words);
* `hadamard` : for each of the six blocks `b` and every message `m`,
  `∑ₛ ψ(m + s u_b) · conj ψ(m + s u_b + w_b) = 0`, where `u_b = coreU b` and `w_b = coreW b`.
  This is the vanishing of the off-diagonal entries of the reduction to the five parties
  `coreS b`: the codewords that agree with a given codeword on `coreS b` are its translates by
  `0`, `u_b`, `2 u_b`.
-/

open scoped BigOperators
open Finset

namespace OpenQuantumProblem35
namespace AME113

lemma golayEncode_sub (m m' : Msg) (k : Fin 11) :
    golayEncode (m - m') k = golayEncode m k - golayEncode m' k := by
  simp only [golayEncode, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma coreW_off' (b : Fin 6) (k : Fin 11) (hk : k ∉ coreS b) : golayEncode (coreW b) k = 0 := by
  rw [golayEncode_eq_encFast]; exact coreW_off b k hk

lemma coreU_on' (b : Fin 6) (k : Fin 11) (hk : k ∈ coreS b) : golayEncode (coreU b) k = 0 := by
  rw [golayEncode_eq_encFast]; exact coreU_on b k hk

variable {ψ : StateVector 11 3}

/-- The total weight of the codewords is `1`. -/
lemma sum_cfg (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) :
    ∑ m : Msg, ‖ψ (cfg m)‖ ^ 2 = 1 := by
  have h1 : ∑ x ∈ univ.image cfg, ‖ψ x‖ ^ 2 = ∑ x : Config 11 3, ‖ψ x‖ ^ 2 := by
    apply Finset.sum_subset (subset_univ _)
    intro x _ hx
    by_contra hne
    have hψx : ψ x ≠ 0 := by
      intro h
      apply hne
      simp [h]
    obtain ⟨m, rfl⟩ := exists_cfg_of_mem (hs x hψx)
    exact hx (mem_image_of_mem _ (mem_univ m))
  have h2 : ∑ x ∈ univ.image cfg, ‖ψ x‖ ^ 2 = ∑ m : Msg, ‖ψ (cfg m)‖ ^ 2 :=
    Finset.sum_image fun m _ m' _ h => cfg_injective h
  rw [← h2, h1, sum_normSq_eq_one hψ]

/-- Every codeword carries weight exactly `1/729`. -/
lemma normSq_cfg (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) (m : Msg) :
    ‖ψ (cfg m)‖ ^ 2 = 1 / 729 := by
  have hsum := sum_cfg hψ hs
  have hcard : ((univ : Finset Msg).card : ℝ) = 729 := by
    rw [card_univ]
    simp [Msg]
  have h0 : ∑ m : Msg, (1 / 729 - ‖ψ (cfg m)‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, hcard]
    norm_num
  have := (Finset.sum_eq_zero_iff_of_nonneg
    (fun m _ => sub_nonneg.2 (normSq_le hψ (cfg m)))).1 h0 m (mem_univ _)
  linarith

lemma smul_cancel_aux : ∀ s s' a : ZMod 3, a ≠ 0 → s * a = s' * a → s = s' := by decide

/-- **Hadamard planes.** For each block `b` and message `m`, the off-diagonal entry of the
reduction to `coreS b` between `m` and `m + w_b` is `∑ₛ ψ(m + s u_b) conj ψ(m + s u_b + w_b) = 0`. -/
lemma hadamard (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) (b : Fin 6) (m : Msg) :
    ∑ s : ZMod 3, ψ (cfg (m + s • coreU b)) * star (ψ (cfg (m + s • coreU b + coreW b))) = 0 := by
  have hxy : ∃ j ∈ coreS b, cfg m j ≠ cfg (m + coreW b) j := by
    obtain ⟨k, hk, hne⟩ := coreW_on b
    refine ⟨k, hk, fun h => hne ?_⟩
    rw [cfg_apply_eq_iff, golayEncode_add] at h
    rw [← golayEncode_eq_encFast]
    linear_combination -h
  have hoff := offdiag_eq_zero hψ (coreS b) (coreS_card b) (cfg m) (cfg (m + coreW b)) hxy
  set F : Config 11 3 → ℂ := fun z => if ∀ j ∈ coreS b, z j = cfg m j then
    ψ z * star (ψ (fun j => if j ∈ coreS b then cfg (m + coreW b) j else z j)) else 0 with hF
  have hsupp : ∀ z ∈ (univ : Finset (Config 11 3)),
      z ∉ (univ : Finset (ZMod 3)).image (fun s => cfg (m + s • coreU b)) → F z = 0 := by
    intro z _ hz
    rw [hF]
    dsimp only
    split_ifs with hc
    · by_contra hne
      have hψz : ψ z ≠ 0 := fun h => hne (by rw [h, zero_mul])
      obtain ⟨m', rfl⟩ := exists_cfg_of_mem (hs z hψz)
      have hker : ∀ k ∈ coreS b, golayEncode (m' - m) k = 0 := by
        intro k hk
        rw [golayEncode_sub, sub_eq_zero]
        exact hc k hk
      obtain ⟨s, hsm⟩ := coreS_kernel b (m' - m) hker
      apply hz
      refine mem_image.2 ⟨s, mem_univ _, ?_⟩
      rw [← hsm, add_sub_cancel]
    · rfl
  have hinj : ∀ s ∈ (univ : Finset (ZMod 3)), ∀ s' ∈ (univ : Finset (ZMod 3)),
      cfg (m + s • coreU b) = cfg (m + s' • coreU b) → s = s' := by
    intro s _ s' _ h
    have h' := add_left_cancel (cfg_injective h)
    obtain ⟨i, hi⟩ := coreU_ne b
    exact smul_cancel_aux s s' (coreU b i) hi (by simpa using congrFun h' i)
  have hval : ∀ s : ZMod 3, F (cfg (m + s • coreU b)) =
      ψ (cfg (m + s • coreU b)) * star (ψ (cfg (m + s • coreU b + coreW b))) := by
    intro s
    have hc : ∀ j ∈ coreS b, cfg (m + s • coreU b) j = cfg m j := by
      intro j hj
      rw [cfg_apply_eq_iff, golayEncode_add, golayEncode_smul, coreU_on' b j hj, mul_zero,
        add_zero]
    have hmerge : (fun j => if j ∈ coreS b then cfg (m + coreW b) j
        else cfg (m + s • coreU b) j) = cfg (m + s • coreU b + coreW b) := by
      funext j
      by_cases hj : j ∈ coreS b
      · rw [if_pos hj, cfg_apply_eq_iff, golayEncode_add, golayEncode_add, golayEncode_add,
          golayEncode_smul, coreU_on' b j hj]
        ring
      · rw [if_neg hj, cfg_apply_eq_iff, golayEncode_add (m + s • coreU b), coreW_off' b j hj,
          add_zero]
    rw [hF]
    dsimp only
    rw [if_pos hc, hmerge]
  rw [← Finset.sum_subset (subset_univ _) hsupp, Finset.sum_image hinj] at hoff
  simpa only [hval] using hoff

end AME113
end OpenQuantumProblem35
