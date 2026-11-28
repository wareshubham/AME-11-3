import AME113.MaxModulus

/-!
# The ternary Golay code

Facts about `golayEncode` used in the proof that no AME(11,3) state is supported on the ternary
Golay code:

* `golayEncode` is linear and injective, so the code has `3 ^ 6 = 729` codewords;
* six weight-5 codewords `coreW b` with supports `coreS b` (blocks of the Steiner system
  $S(4,5,11)$) and six weight-6 codewords `coreU b` vanishing on `coreS b`, such that the
  codewords vanishing on `coreS b` are exactly `0`, `coreU b` and `2 • coreU b`;
* the twelve messages `coreU b`, `coreW b` span a four-dimensional subspace, with basis `basisX`
  and coordinates `ub b`, `wb b`.

The finite facts are checked by kernel evaluation over the `729` messages.
-/

open scoped BigOperators
open Finset

namespace OpenQuantumProblem35
namespace AME113

/-- Messages of the ternary Golay code. -/
abbrev Msg := Fin 6 → ZMod 3

/-- The codeword of a message, as a configuration of eleven qutrits. -/
def cfg (m : Msg) : Config 11 3 := fun k => (golayEncode m k : Fin 3)

lemma golayEncode_add (m m' : Msg) (k : Fin 11) :
    golayEncode (m + m') k = golayEncode m k + golayEncode m' k := by
  simp only [golayEncode, Pi.add_apply, add_mul, sum_add_distrib]

lemma golayEncode_smul (s : ZMod 3) (m : Msg) (k : Fin 11) :
    golayEncode (s • m) k = s * golayEncode m k := by
  simp only [golayEncode, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

lemma golayEncode_zero (k : Fin 11) : golayEncode 0 k = 0 := by
  simp [golayEncode]

lemma cfg_mem (m : Msg) : cfg m ∈ ternaryGolayCode :=
  ⟨m, fun k => ZMod.natCast_zmod_val (golayEncode m k)⟩

lemma exists_cfg_of_mem {x : Config 11 3} (hx : x ∈ ternaryGolayCode) : ∃ m, x = cfg m := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m, funext fun k => Fin.ext ?_⟩
  have h := congrArg ZMod.val (hm k)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (x k).2] at h
  exact h

lemma cfg_apply_eq_iff (m m' : Msg) (k : Fin 11) :
    cfg m k = cfg m' k ↔ golayEncode m k = golayEncode m' k := Iff.rfl

/-! ### Fast evaluation and enumeration of messages -/

/-- The generator matrix: row `i` is the generator polynomial shifted by `i`. -/
def genMat : Fin 6 → Fin 11 → ZMod 3 :=
  ![![2, 2, 1, 2, 0, 1, 0, 0, 0, 0, 0],
    ![0, 2, 2, 1, 2, 0, 1, 0, 0, 0, 0],
    ![0, 0, 2, 2, 1, 2, 0, 1, 0, 0, 0],
    ![0, 0, 0, 2, 2, 1, 2, 0, 1, 0, 0],
    ![0, 0, 0, 0, 2, 2, 1, 2, 0, 1, 0],
    ![0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 1]]

lemma genMat_eq : ∀ i : Fin 6, ∀ k : Fin 11,
    (if h : (k.1 + 11 - i.1) % 11 < 6 then golayGenerator ⟨(k.1 + 11 - i.1) % 11, h⟩ else 0) =
      genMat i k := by
  decide +kernel

/-- The encoding map with the sum written out. -/
def encFast (m : Msg) (k : Fin 11) : ZMod 3 :=
  m 0 * genMat 0 k + m 1 * genMat 1 k + m 2 * genMat 2 k + m 3 * genMat 3 k +
    m 4 * genMat 4 k + m 5 * genMat 5 k

lemma golayEncode_eq_encFast (m : Msg) (k : Fin 11) : golayEncode m k = encFast m k := by
  rw [golayEncode, encFast, Fin.sum_univ_six]
  simp only [genMat_eq]

/-- The message with base-3 digits of `n` (most significant digit first). -/
def msgOf (n : ℕ) : Msg := fun i => ((n / 3 ^ (5 - i.1) % 3 : ℕ) : ZMod 3)

lemma exists_msgOf (m : Msg) : ∃ n < 729, msgOf n = m := by
  have h0 := (m 0).isLt; have h1 := (m 1).isLt; have h2 := (m 2).isLt
  have h3 := (m 3).isLt; have h4 := (m 4).isLt; have h5 := (m 5).isLt
  refine ⟨(m 0).val * 243 + (m 1).val * 81 + (m 2).val * 27 + (m 3).val * 9 + (m 4).val * 3 +
    (m 5).val, ?_, ?_⟩
  · simp only [ZMod.val] at *
    omega
  · funext i
    rw [msgOf, ← ZMod.natCast_zmod_val (m i)]
    congr 1
    simp only [ZMod.val] at *
    fin_cases i <;> simp <;> omega

lemma forall_msg {p : Msg → Prop} (h : ∀ n < 729, p (msgOf n)) : ∀ m, p m := by
  intro m
  obtain ⟨n, hn, rfl⟩ := exists_msgOf m
  exact h n hn

/-! ### Injectivity -/

lemma encFast_injective_aux :
    ∀ n < 729, (∀ k : Fin 11, encFast (msgOf n) k = 0) → msgOf n = 0 := by
  decide +kernel

lemma golayEncode_eq_zero {m : Msg} (h : ∀ k, golayEncode m k = 0) : m = 0 := by
  have := forall_msg (p := fun m => (∀ k : Fin 11, encFast m k = 0) → m = 0)
    encFast_injective_aux m
  exact this fun k => by rw [← golayEncode_eq_encFast]; exact h k

lemma cfg_injective : Function.Injective cfg := by
  intro m m' h
  have h' : ∀ k, golayEncode (m - m') k = 0 := by
    intro k
    have hk : golayEncode m k = golayEncode m' k := congrFun h k
    have : m - m' = m + (-1 : ZMod 3) • m' := by
      funext i; simp [sub_eq_add_neg]
    rw [this, golayEncode_add, golayEncode_smul, hk]
    ring
  exact sub_eq_zero.1 (golayEncode_eq_zero h')

/-! ### Six blocks of the Steiner system -/

/-- Six blocks of the Steiner system $S(4,5,11)$ formed by the supports of weight-5 codewords. -/
def coreS : Fin 6 → Finset (Fin 11) :=
  ![{0, 1, 2, 3, 5}, {0, 1, 2, 4, 10}, {0, 3, 4, 6, 9}, {0, 3, 7, 8, 10}, {0, 4, 5, 7, 8},
    {0, 5, 6, 9, 10}]

/-- Messages of weight-5 codewords supported on `coreS b`. -/
def coreW : Fin 6 → Msg :=
  ![![1, 0, 0, 0, 0, 0], ![1, 1, 1, 2, 0, 2], ![1, 2, 2, 0, 2, 0], ![1, 2, 2, 0, 0, 2],
    ![1, 2, 2, 2, 0, 0], ![1, 2, 2, 2, 1, 2]]

/-- Messages of weight-6 codewords supported on the complement of `coreS b`. -/
def coreU : Fin 6 → Msg :=
  ![![0, 0, 0, 0, 1, 2], ![0, 0, 0, 1, 2, 0], ![0, 1, 1, 0, 0, 1], ![0, 1, 1, 0, 1, 0],
    ![0, 1, 1, 1, 2, 1], ![0, 1, 1, 1, 0, 0]]

lemma coreS_card : ∀ b, (coreS b).card = 5 := by decide +kernel

lemma coreW_off : ∀ b, ∀ k, k ∉ coreS b → encFast (coreW b) k = 0 := by decide +kernel

lemma coreW_on : ∀ b, ∃ k ∈ coreS b, encFast (coreW b) k ≠ 0 := by decide +kernel

lemma coreU_on : ∀ b, ∀ k ∈ coreS b, encFast (coreU b) k = 0 := by decide +kernel

lemma coreU_ne : ∀ b, ∃ i, coreU b i ≠ 0 := by decide +kernel

lemma coreS_kernel_aux : ∀ b : Fin 6, ∀ n < 729, (∀ k ∈ coreS b, encFast (msgOf n) k = 0) →
    msgOf n = 0 ∨ msgOf n = coreU b ∨ msgOf n = (2 : ZMod 3) • coreU b := by
  decide +kernel

/-- The codewords vanishing on `coreS b` are `0`, `coreU b` and `2 • coreU b`. -/
lemma coreS_kernel (b : Fin 6) (m : Msg) (h : ∀ k ∈ coreS b, golayEncode m k = 0) :
    ∃ s : ZMod 3, m = s • coreU b := by
  have := forall_msg (p := fun m => (∀ k ∈ coreS b, encFast m k = 0) →
    m = 0 ∨ m = coreU b ∨ m = (2 : ZMod 3) • coreU b) (coreS_kernel_aux b) m
    (fun k hk => by rw [← golayEncode_eq_encFast]; exact h k hk)
  rcases this with h0 | h1 | h2
  · exact ⟨0, by rw [h0, zero_smul]⟩
  · exact ⟨1, by rw [h1, one_smul]⟩
  · exact ⟨2, h2⟩

/-! ### The four-dimensional subspace spanned by the six blocks -/

/-- Local coordinates: points of the subspace `X` spanned by `coreU b`, `coreW b`. -/
abbrev Pt := Fin 4 → ZMod 3

/-- A basis of `X`. -/
def basisX : Fin 4 → Msg :=
  ![![0, 0, 0, 0, 1, 2], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 2, 0], ![1, 1, 1, 2, 0, 2]]

/-- The embedding of `X` into the message space. -/
def embX (c : Pt) : Msg := c 0 • basisX 0 + c 1 • basisX 1 + c 2 • basisX 2 + c 3 • basisX 3

lemma embX_add (c c' : Pt) : embX (c + c') = embX c + embX c' := by
  simp only [embX, Pi.add_apply, add_smul]
  abel

lemma embX_smul (s : ZMod 3) (c : Pt) : embX (s • c) = s • embX c := by
  simp only [embX, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]

/-- Coordinates of `coreU b` in the basis `basisX`. -/
def ub : Fin 6 → Pt :=
  ![![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 2, 1, 1], ![2, 2, 1, 1], ![1, 2, 2, 1], ![2, 2, 2, 1]]

/-- Coordinates of `coreW b` in the basis `basisX`. -/
def wb : Fin 6 → Pt :=
  ![![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 2, 2, 2], ![2, 2, 2, 2], ![1, 2, 1, 2], ![2, 2, 1, 2]]

lemma embX_ub : ∀ b, embX (ub b) = coreU b := by decide +kernel

lemma embX_wb : ∀ b, embX (wb b) = coreW b := by decide +kernel

end AME113
end OpenQuantumProblem35
