import AME113.GolayPlanes
import AME113.GolayLocal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# No AME(11,3) state is supported on the ternary Golay code

Suppose that the nonzero amplitudes of an AME(11,3) state `ψ` all lie on the ternary Golay code.

1. Every codeword carries weight `1/729` (`normSq_cfg`), so `G c = 27 ψ(c)` has modulus one on the
   subspace `X` of the six blocks.
2. The Hadamard-plane conditions (`hadamard`) say that three numbers of modulus one sum to zero;
   hence the second difference `Δ = G(c+u+w) G(c) conj G(c+u) conj G(c+w)` is a primitive cube root
   of unity (`three_units`).
3. Writing `G = exp(iθ)` and `x = 3θ/(2π)`, the second differences of `x` are integers that are not
   divisible by `3`.
4. By the lattice step they are the second differences of an integer-valued `Q`; reducing `Q`
   modulo `3` contradicts `no_mod3`.
-/

open scoped BigOperators ComplexConjugate
open Finset Complex

namespace OpenQuantumProblem35
namespace AME113

/-- Three complex numbers of modulus one with sum zero: the ratio `t = b / a` satisfies
`t ^ 2 + t + 1 = 0`. -/
lemma three_units {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : a + b + c = 0) :
    (b * conj a) ^ 2 + b * conj a + 1 = 0 := by
  have haa : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have hbb : b * conj b = 1 := by rw [Complex.mul_conj', hb]; norm_num
  have hcc : c * conj c = 1 := by rw [Complex.mul_conj', hc]; norm_num
  set t := b * conj a with ht
  have htt : t * conj t = 1 := by
    rw [ht, map_mul, Complex.conj_conj]
    linear_combination (b * conj b) * haa + hbb
  have hs : c * conj a = -1 - t := by
    have : (a + b + c) * conj a = 0 := by rw [h, zero_mul]
    linear_combination this - haa
  have hss : (c * conj a) * conj (c * conj a) = 1 := by
    rw [map_mul, Complex.conj_conj]
    linear_combination (c * conj c) * haa + hcc
  rw [hs, map_sub, map_neg, map_one] at hss
  have hsum : t + conj t = -1 := by linear_combination hss - htt
  linear_combination t * hsum - htt

lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ s : ZMod 3, f s = f 0 + f 1 + f 2 := by
  have : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

variable {ψ : StateVector 11 3}

/-- The amplitudes on the subspace `X`, rescaled to modulus one. -/
noncomputable def Gx (ψ : StateVector 11 3) (c : Pt) : ℂ := 27 * ψ (cfg (embX c))

lemma norm_Gx (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) (c : Pt) :
    ‖Gx ψ c‖ = 1 := by
  have h := normSq_cfg hψ hs (embX c)
  have hn : ‖ψ (cfg (embX c))‖ = 1 / 27 := by
    have h0 : 0 ≤ ‖ψ (cfg (embX c))‖ := norm_nonneg _
    nlinarith [h]
  rw [Gx, norm_mul, hn]
  norm_num

lemma hadamard_Gx (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) (b : Fin 6)
    (c : Pt) : ∑ s : ZMod 3, Gx ψ (c + s • ub b) * conj (Gx ψ (c + s • ub b + wb b)) = 0 := by
  have h := hadamard hψ hs b (embX c)
  have hpt : ∀ s : ZMod 3, embX c + s • coreU b = embX (c + s • ub b) := by
    intro s
    rw [embX_add, embX_smul, embX_ub]
  have hpt' : ∀ s : ZMod 3, embX (c + s • ub b) + coreW b = embX (c + s • ub b + wb b) := by
    intro s
    rw [embX_add (c + s • ub b), embX_wb]
  simp only [hpt, hpt'] at h
  have : ∀ s : ZMod 3, Gx ψ (c + s • ub b) * conj (Gx ψ (c + s • ub b + wb b)) =
      729 * (ψ (cfg (embX (c + s • ub b))) * star (ψ (cfg (embX (c + s • ub b + wb b))))) := by
    intro s
    rw [Gx, Gx, map_mul, Complex.star_def]
    have : conj (27 : ℂ) = 27 := by
      rw [show (27 : ℂ) = ((27 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [this]
    ring
  rw [sum_congr rfl fun s _ => this s, ← mul_sum, h, mul_zero]

/-- The multiplicative second difference along block `b` is a primitive cube root of unity. -/
lemma cube_root (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) (b : Fin 6) (c : Pt) :
    (Gx ψ (c + ub b + wb b) * Gx ψ c * conj (Gx ψ (c + ub b)) * conj (Gx ψ (c + wb b))) ^ 2 +
      Gx ψ (c + ub b + wb b) * Gx ψ c * conj (Gx ψ (c + ub b)) * conj (Gx ψ (c + wb b)) + 1 = 0 := by
  have h := hadamard_Gx hψ hs b c
  rw [sum_zmod3] at h
  simp only [zero_smul, add_zero, one_smul, two_smul] at h
  have hn : ∀ c', ‖Gx ψ c'‖ = 1 := norm_Gx hψ hs
  have hu : ∀ c' c'' : Pt, ‖Gx ψ c' * conj (Gx ψ c'')‖ = 1 := by
    intro c' c''
    rw [norm_mul, Complex.norm_conj, hn, hn, mul_one]
  have key := three_units (hu c (c + wb b)) (hu (c + ub b) (c + ub b + wb b))
    (hu (c + (ub b + ub b)) (c + (ub b + ub b) + wb b)) h
  have := congrArg conj key
  rw [map_add, map_add, map_pow, map_one, map_zero] at this
  simp only [map_mul, Complex.conj_conj] at this
  linear_combination this

/-- Phases of the rescaled amplitudes, in units of `2π/3`. -/
noncomputable def phase (ψ : StateVector 11 3) (c : Pt) : ℝ := 3 * arg (Gx ψ c) / (2 * Real.pi)

lemma Gx_eq_exp (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) (c : Pt) :
    Gx ψ c = exp (arg (Gx ψ c) * I) := by
  have h := norm_mul_exp_arg_mul_I (Gx ψ c)
  rw [norm_Gx hψ hs c] at h
  simpa using h.symm

lemma conj_exp_real_mul_I (θ : ℝ) : conj (exp (θ * I)) = exp (-(θ * I)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- The second differences of the phases are integers not divisible by `3`. -/
lemma phase_Lop (hψ : IsAME ψ) (hs : ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode) (b : Fin 6) (c : Pt) :
    ∃ n : ℤ, Lop (phase ψ) b c = n ∧ ¬ (3 : ℤ) ∣ n := by
  set θ : Pt → ℝ := fun c => arg (Gx ψ c) with hθ
  set φ : ℝ := θ (c + ub b + wb b) - θ (c + ub b) - θ (c + wb b) + θ c with hφ
  set Δ : ℂ := Gx ψ (c + ub b + wb b) * Gx ψ c * conj (Gx ψ (c + ub b)) *
    conj (Gx ψ (c + wb b)) with hΔ
  have hΔexp : Δ = exp (φ * I) := by
    rw [hΔ, Gx_eq_exp hψ hs (c + ub b + wb b), Gx_eq_exp hψ hs c, Gx_eq_exp hψ hs (c + ub b),
      Gx_eq_exp hψ hs (c + wb b), conj_exp_real_mul_I, conj_exp_real_mul_I, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, hφ]
    congr 1
    simp only [hθ]
    push_cast
    ring
  have hroot : Δ ^ 2 + Δ + 1 = 0 := cube_root hψ hs b c
  have hcube : exp ((3 * φ : ℝ) * I) = 1 := by
    have h3 : Δ ^ 3 = 1 := by linear_combination (Δ - 1) * hroot
    rw [hΔexp, ← Complex.exp_nat_mul] at h3
    rw [← h3]
    congr 1
    push_cast
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hcube
  have hn' : 3 * φ = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  refine ⟨n, ?_, ?_⟩
  · have hL : Lop (phase ψ) b c = 3 * φ / (2 * Real.pi) := by
      simp only [Lop, phase, hφ, hθ]
      ring
    rw [hL, hn']
    field_simp
  · rintro ⟨k, rfl⟩
    have hφk : φ = k * (2 * Real.pi) := by
      push_cast at hn'
      linarith
    have hΔ1 : Δ = 1 := by
      rw [hΔexp, hφk]
      push_cast
      rw [show (k : ℂ) * (2 * Real.pi) * I = k * (2 * Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hΔ1] at hroot
    norm_num at hroot

/-- **No AME(11,3) state is supported on the ternary Golay code.** -/
theorem not_supported_on_golay (hψ : IsAME ψ) : ¬ ∀ x, ψ x ≠ 0 → x ∈ ternaryGolayCode := by
  intro hs
  choose n hn using phase_Lop hψ hs
  obtain ⟨Q, hQ⟩ := lattice (phase ψ) fun b c => ⟨n b c, (hn b c).1⟩
  apply no_mod3 fun c => (Q c : ZMod 3)
  intro b c
  have hQn : Lop Q b c = n b c := by
    have := (hQ b c).symm.trans (hn b c).1
    exact_mod_cast this
  have hcast : Lop (fun c => (Q c : ZMod 3)) b c = ((Lop Q b c : ℤ) : ZMod 3) := by
    simp only [Lop]
    push_cast
    ring
  rw [hcast, hQn]
  intro h0
  exact (hn b c).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd (n b c) 3).1 h0)

end AME113
end OpenQuantumProblem35
