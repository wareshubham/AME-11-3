import AME113Results.LogicalLineData
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.IntervalCases

namespace AME113Results.LogicalLine

open Finset

/-- The three row sums of a 3-by-3 table. -/
def inRow (r : Row) (j : Cell) : Bool := j.val / 3 == r.val

/-- The nine coordinate constraints followed by the nine affine line constraints. -/
def onBoundary (b : Boundary) (j : Cell) : Bool :=
  if b.val < 9 then j.val == b.val
  else j.val % 3 == (((b.val - 9) / 3) * (j.val / 3) + b.val % 3) % 3

def boundaryValue (b : Boundary) : ℤ := if b.val < 9 then 0 else 6

def rowSum {R : Type*} [AddCommMonoid R] (x : Cell → R) (r : Row) : R :=
  ∑ j, if inRow r j then x j else 0

def boundarySum {R : Type*} [AddCommMonoid R] (x : Cell → R) (b : Boundary) : R :=
  ∑ j, if onBoundary b j then x j else 0

def ValidAction (a : Action) : Prop :=
  (∀ i j : Cell, a.cell[i] = a.cell[j] → i = j) ∧
  (∀ i j : Boundary, a.boundary[i] = a.boundary[j] → i = j) ∧
  (∀ (r : Row) (j : Cell), inRow (a.row[r]) (a.cell[j]) = inRow r j) ∧
  (∀ (b : Boundary) (j : Cell), onBoundary (a.boundary[b]) (a.cell[j]) = onBoundary b j) ∧
  (∀ b : Boundary, boundaryValue (a.boundary[b]) = boundaryValue b)

instance (a : Action) : Decidable (ValidAction a) := by
  unfold ValidAction
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem actions_valid : ∀ i : Fin 108, ValidAction actions[i] := by
  decide +kernel

def isActive (cert : ActiveCertificate) (b : Boundary) : Bool := cert.mask.testBit b.val

def ValidCertificate (cert : ActiveCertificate) : Prop :=
  let v := cert.numerator.get
  let d := cert.denominator
  if cert.singular then
    (∃ j, v j ≠ 0) ∧
    (∀ r, rowSum v r = 0) ∧
    (∀ b, isActive cert b → boundarySum v b = 0)
  else
    0 < d ∧
    (∀ r, rowSum v r = 4*d) ∧
    (∀ b, isActive cert b → boundarySum v b = boundaryValue b*d) ∧
    ((∀ j, 0 ≤ v j) → (∀ b, 9 ≤ b.val → boundarySum v b ≤ 6*d) →
      (∑ j, v j ^ 2) ≤ 30*d^2)

instance (cert : ActiveCertificate) : Decidable (ValidCertificate cert) := by
  unfold ValidCertificate
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem certificates_valid : ∀ i : Fin 233, ValidCertificate certificates[i] := by
  decide +kernel

def maskOf (l : List Boundary) : ℕ :=
  l.foldr (fun b mask => (2 ^ b.val) ||| mask) 0

theorem testBit_maskOf (l : List Boundary) (b : Boundary) :
    (maskOf l).testBit b.val = true ↔ b ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons c l ih =>
    change ((2 ^ c.val) ||| maskOf l).testBit b.val = true ↔ b ∈ c :: l
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      List.mem_cons]
    simp only [Fin.val_inj, eq_comm]

def selected (cert : ActiveCertificate) : List Boundary :=
  (List.finRange 18).filter (isActive cert)

def imageMask (cert : ActiveCertificate) (a : Action) : ℕ :=
  maskOf ((selected cert).map a.boundary.get)

def images : List ℕ :=
  certificates.toList.flatMap fun cert => actions.toList.map (imageMask cert)

def sixMasks : List ℕ :=
  ((List.finRange 18).sublistsLen 6).map maskOf

def setOfMasks (l : List ℕ) : ℕ :=
  l.foldl (fun bits m => bits ||| (1 <<< m)) 0

private theorem bit_foldl (l : List ℕ) (bits m : ℕ) :
    (l.foldl (fun x n => x ||| (1 <<< n)) bits).testBit m = true ↔
      bits.testBit m = true ∨ m ∈ l := by
  induction l generalizing bits with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons, or_assoc]
    simp only [eq_comm]

theorem bit_setOfMasks (l : List ℕ) (m : ℕ) :
    (setOfMasks l).testBit m = true ↔ m ∈ l := by
  simpa [setOfMasks] using bit_foldl l 0 m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem images_cover : setOfMasks images = setOfMasks sixMasks := by
  decide +kernel

theorem six_mask_in_images {s : List Boundary} (hs : List.Sublist s (List.finRange 18))
    (hlen : s.length = 6) :
    ∃ cert ∈ certificates.toList, ∃ a ∈ actions.toList, imageMask cert a = maskOf s := by
  have hmem : maskOf s ∈ sixMasks := List.mem_map.mpr ⟨s, List.mem_sublistsLen.mpr ⟨hs, hlen⟩, rfl⟩
  have hi : maskOf s ∈ images := by
    rw [← bit_setOfMasks, images_cover, bit_setOfMasks]
    exact hmem
  obtain ⟨cert, hc, ha⟩ := List.mem_flatMap.mp hi
  obtain ⟨a, ha, he⟩ := List.mem_map.mp ha
  exact ⟨cert, hc, a, ha, he⟩

end AME113Results.LogicalLine
