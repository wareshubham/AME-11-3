/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under Apache-2.0. See ../LICENSE-FormalConjectures.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/-!
# Definitions of Open Quantum Problem 35

The definitions below are copied verbatim from
`FormalConjectures/OpenQuantumProblems/35.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(commit `e47a327f`), with the `category` and `AMS` attributes removed, followed by the definition of
the ternary Golay code that the companion pull request adds to that file. The theorems of this
project are stated in terms of these definitions, so that they can be compared with the statements
in `35.lean` line by line.
-/

open scoped BigOperators

namespace OpenQuantumProblem35

/- ## Basic structures -/

/-- A computational-basis configuration of $n$ parties with local dimension $d$. -/
abbrev Config (n d : ℕ) := Fin n → Fin d

/-- A state vector in the computational basis, viewed as a finite-dimensional Hilbert space. -/
abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

/-- Build a state vector from its computational-basis amplitudes. -/
abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

/-- A state vector can be evaluated on a computational-basis configuration to read its amplitude. -/
instance {n d : ℕ} : CoeFun (StateVector n d) (fun _ => Config n d → ℂ) where
  coe ψ := ψ.ofLp

/-- A state built from amplitudes has those amplitudes as its coordinates. -/
@[simp]
lemma mkStateVector_apply {n d : ℕ} (ψ : Config n d → ℂ) (x : Config n d) :
    mkStateVector ψ x = ψ x := rfl

/-- A state vector is normalized if it has $L^2$ norm $1$. -/
def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

/-- Permute the parties of a configuration. -/
def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

/-- Permute the parties of a state vector. -/
def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ (permuteConfig π x)

/-- Evaluating a permuted state vector reads the amplitude at the permuted configuration. -/
@[simp]
lemma permuteState_apply {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) (x : Config n d) :
    permuteState π ψ x = ψ (permuteConfig π x) := by
  rw [permuteState, mkStateVector_apply]

/--
Merge a configuration on the first $m$ parties and a configuration on the remaining $n-m$
parties into a configuration on all $n$ parties.
-/
def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, by
        have him : m ≤ i.1 := Nat.le_of_not_gt hi
        omega⟩

/-- The embedding of the first $m$ indices into $\mathrm{Fin}\, n$. -/
def leftIndex {m n : ℕ} (hm : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.1, lt_of_lt_of_le i.2 hm⟩

/-- The embedding of the last $n-m$ indices into $\mathrm{Fin}\, n$. -/
def rightIndex {m n : ℕ} (hm : m ≤ n) (i : Fin (n - m)) : Fin n :=
  ⟨m + i.1, by omega⟩

/-- Combining and then restricting to the left block recovers the left input. -/
@[simp]
lemma combineFirst_leftIndex {n d m : ℕ} (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) (i : Fin m) :
    combineFirst (n := n) (d := d) m hm x y (leftIndex hm i) = x i := by
  simp [combineFirst, leftIndex, i.2]

/-- Combining and then restricting to the right block recovers the right input. -/
@[simp]
lemma combineFirst_rightIndex {n d m : ℕ} (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) (i : Fin (n - m)) :
    combineFirst (n := n) (d := d) m hm x y (rightIndex hm i) = y i := by
  have hnot : ¬ m + i.1 < m := by omega
  simp [combineFirst, rightIndex, hnot]

/- ## Reduced density matrices and AME -/

/--
The reduced density matrix obtained by tracing out the last $n-m$ parties.

The subsystem is always the first $m$ parties; different subsystems are handled by first
permuting the parties.
-/
noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ (combineFirst (n := n) (d := d) m hm y z))

/-- The maximally mixed state on $m$ parties. -/
noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

/-- A state has maximally mixed reduction on the first $m$ parties. -/
def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

/--
A state $\psi$ is absolutely maximally entangled.

Standard AME definitions quantify over all subsets $A \subseteq \mathrm{Fin}\, n$ with
$|A| \le \lfloor n/2 \rfloor$ and require that the reduction on $A$ be maximally mixed.
For pure states it is enough to check subsets of size exactly $\lfloor n/2 \rfloor$; see the
references of Helwig--Cui--Riera--Latorre--Lo (2012) and
Goyeneche--Alsina--Latorre--Riera--Życzkowski (2015). In this file, a subsystem of that size is
encoded by first permuting the chosen parties to the front and then tracing out the remaining
parties.

We also require $\psi$ to be normalized explicitly.
-/
def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

/-- Existence of an $\mathrm{AME}(n,d)$ state. -/
def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

/-- The number of computational-basis configurations on $m$ parties of local dimension $d$ is $d^m$. -/
@[simp]
lemma card_config (m d : ℕ) : Fintype.card (Config m d) = d ^ m := by
  simp [Config]

/-- The matrix entries of the maximally mixed state are diagonal and equal to the inverse subsystem dimension. -/
lemma maximallyMixed_apply {m d : ℕ} (x y : Config m d) :
    maximallyMixed m d x y =
      if x = y then ((Fintype.card (Config m d) : ℂ)⁻¹) else 0 := by
  by_cases h : x = y
  · subst h
    simp [maximallyMixed]
  · simp [maximallyMixed, h]

/- ## The ternary Golay code (added to `35.lean` by the companion pull request) -/

/-- Coefficients, lowest degree first, of the generator polynomial $g(x) = x^5 + 2x^3 + x^2 + 2x + 2$
of the ternary Golay code. -/
def golayGenerator : Fin 6 → ZMod 3 := ![2, 2, 1, 2, 0, 1]

/-- Coordinate $k$ of the codeword of the ternary Golay code with message $m$:
$c_k = \sum_i m_i\, g_{(k - i) \bmod 11}$, where $g_t = 0$ for $t \ge 6$. -/
def golayEncode (m : Fin 6 → ZMod 3) (k : Fin 11) : ZMod 3 :=
  ∑ i : Fin 6, m i *
    (if h : (k.1 + 11 - i.1) % 11 < 6 then golayGenerator ⟨(k.1 + 11 - i.1) % 11, h⟩ else 0)

/-- The ternary Golay code $[11,6,5]_3$, the cyclic code of length $11$ over $\mathbb{F}_3$ generated
by $g$, viewed as a set of computational-basis configurations of $11$ qutrits. -/
def ternaryGolayCode : Set (Config 11 3) :=
  {x | ∃ m : Fin 6 → ZMod 3, ∀ k, ((x k : ℕ) : ZMod 3) = golayEncode m k}

end OpenQuantumProblem35
