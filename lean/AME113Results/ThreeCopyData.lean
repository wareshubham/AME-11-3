import Std

/-! Small inverse minors for the cuts required by the five grouped three-copy tests. -/

namespace AME113Results.ThreeCopy

abbrev Overlap := Fin 5
abbrev Mask := Fin 16

structure CutCertificate where
  selected : Array Nat
  inverse : Array (Array Nat)

private def emptyCertificate : CutCertificate := ⟨#[], #[]⟩

/-- The smaller side of the block union encoded by a mask. -/
def leftSites (overlap : Overlap) (mask : Mask) : List Nat :=
  let k := overlap.val + 1
  let block i :=
    if i < 6-k then 0 else if i < 2*(6-k) then 1 else if i < 12-k then 2 else 3
  (List.range 11).filter fun i => Nat.testBit mask.val (block i)

private def dot (graph : Array (Array Nat)) (rows : List Nat) (c : CutCertificate)
    (i j : Fin 5) : Nat :=
  ((List.range rows.length).map fun k =>
    graph[rows[i.val]!]![c.selected[k]!]! * c.inverse[k]![j.val]!).sum % 3

/-- A selected square minor with a checked right inverse over the ternary field. -/
def ValidMinor (graph : Array (Array Nat)) (rows : List Nat) (c : CutCertificate) : Prop :=
  c.selected.size = rows.length ∧ c.selected.toList.Nodup ∧
  (∀ i : Fin 5, i.val < rows.length → c.selected[i.val]! < 11 ∧ c.selected[i.val]! ∉ rows) ∧
  ∀ i j : Fin 5, i.val < rows.length → j.val < rows.length →
    dot graph rows c i j = if i = j then 1 else 0

instance (g : Array (Array Nat)) (rows : List Nat) (c : CutCertificate) :
    Decidable (ValidMinor g rows c) := by unfold ValidMinor; infer_instance

def graph0 : Array (Array Nat) := #[
  #[0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 0],
  #[0, 0, 0, 1, 2, 0, 1, 2, 0, 2, 2],
  #[0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 2],
  #[2, 1, 2, 0, 2, 2, 0, 2, 1, 0, 2],
  #[0, 2, 0, 2, 0, 2, 1, 0, 0, 0, 2],
  #[2, 0, 0, 2, 2, 0, 1, 0, 1, 1, 0],
  #[0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0],
  #[2, 2, 1, 2, 0, 0, 0, 0, 1, 1, 2],
  #[2, 0, 1, 1, 0, 1, 1, 1, 0, 0, 2],
  #[2, 2, 0, 0, 0, 1, 1, 1, 0, 0, 2],
  #[0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0]
]
def certificates0 : Array CutCertificate := #[
  emptyCertificate,
  ⟨#[5, 6, 7, 8, 9], #[#[2, 1, 1, 1, 2], #[2, 1, 1, 1, 0], #[2, 1, 0, 2, 2], #[1, 2, 1, 1, 1], #[0, 2, 1, 2, 1]]⟩,
  ⟨#[0, 1, 2, 3, 4], #[#[2, 2, 2, 1, 0], #[1, 1, 1, 2, 2], #[1, 1, 0, 1, 1], #[1, 1, 2, 1, 2], #[2, 0, 2, 1, 1]]⟩,
  emptyCertificate,
  ⟨#[1], #[#[2]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  ⟨#[5, 6, 7, 8, 9], #[#[2, 1, 1, 1, 2], #[2, 1, 1, 1, 0], #[2, 1, 0, 2, 2], #[1, 2, 1, 1, 1], #[0, 2, 1, 2, 1]]⟩,
  ⟨#[0, 1, 2, 3, 4], #[#[2, 2, 2, 1, 0], #[1, 1, 1, 2, 2], #[1, 1, 0, 1, 1], #[1, 1, 2, 1, 2], #[2, 0, 2, 1, 1]]⟩,
  emptyCertificate,
  ⟨#[1], #[#[2]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate
]

def graph1 : Array (Array Nat) := #[
  #[0, 0, 2, 0, 0, 2, 1, 0, 0, 2, 2],
  #[0, 0, 2, 2, 1, 1, 0, 1, 0, 2, 1],
  #[2, 2, 0, 0, 1, 2, 1, 1, 2, 2, 1],
  #[0, 2, 0, 0, 0, 0, 2, 2, 1, 0, 0],
  #[0, 1, 1, 0, 0, 1, 2, 1, 2, 0, 1],
  #[2, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0],
  #[1, 0, 1, 2, 2, 1, 0, 0, 0, 2, 2],
  #[0, 1, 1, 2, 1, 2, 0, 0, 2, 1, 2],
  #[0, 0, 2, 1, 2, 0, 0, 2, 0, 0, 0],
  #[2, 2, 2, 0, 0, 1, 2, 1, 0, 0, 1],
  #[2, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0]
]
def certificates1 : Array CutCertificate := #[
  emptyCertificate,
  ⟨#[4, 5, 6, 7], #[#[1, 1, 0, 1], #[1, 1, 2, 0], #[2, 1, 2, 0], #[1, 2, 1, 2]]⟩,
  ⟨#[0, 1, 2, 3], #[#[1, 1, 2, 1], #[1, 1, 1, 2], #[0, 2, 2, 1], #[1, 0, 0, 2]]⟩,
  emptyCertificate,
  ⟨#[0, 2], #[#[1, 2], #[2, 0]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  ⟨#[0], #[#[2]]⟩,
  ⟨#[4, 5, 6, 7, 8], #[#[2, 2, 0, 0, 2], #[2, 2, 2, 2, 2], #[0, 2, 2, 2, 2], #[2, 0, 1, 1, 2], #[2, 2, 0, 1, 1]]⟩,
  ⟨#[0, 1, 2, 3, 8], #[#[1, 2, 1, 2, 1], #[1, 1, 1, 2, 0], #[0, 1, 0, 0, 2], #[1, 0, 0, 2, 0], #[0, 2, 1, 2, 2]]⟩,
  emptyCertificate,
  ⟨#[0, 1, 2], #[#[0, 1, 1], #[1, 1, 2], #[2, 0, 0]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate
]

def graph2 : Array (Array Nat) := #[
  #[0, 0, 1, 2, 2, 0, 1, 0, 0, 1, 1],
  #[0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 1],
  #[1, 0, 0, 0, 1, 0, 1, 2, 0, 2, 1],
  #[2, 0, 0, 0, 2, 1, 2, 1, 1, 2, 2],
  #[2, 0, 1, 2, 0, 0, 1, 1, 1, 2, 0],
  #[0, 1, 0, 1, 0, 0, 2, 2, 2, 1, 0],
  #[1, 1, 1, 2, 1, 2, 0, 2, 1, 0, 1],
  #[0, 0, 2, 1, 1, 2, 2, 0, 1, 0, 0],
  #[0, 2, 0, 1, 1, 2, 1, 1, 0, 2, 2],
  #[1, 2, 2, 2, 2, 1, 0, 0, 2, 0, 0],
  #[1, 1, 1, 2, 0, 0, 1, 0, 2, 0, 0]
]
def certificates2 : Array CutCertificate := #[
  emptyCertificate,
  ⟨#[3, 4, 5], #[#[2, 0, 2], #[0, 0, 1], #[0, 1, 0]]⟩,
  ⟨#[0, 1, 2], #[#[2, 0, 0], #[0, 0, 1], #[2, 1, 0]]⟩,
  emptyCertificate,
  ⟨#[0, 1, 2], #[#[1, 1, 1], #[0, 0, 2], #[0, 2, 0]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  ⟨#[0, 1], #[#[2, 2], #[1, 2]]⟩,
  ⟨#[3, 4, 5, 6, 7], #[#[2, 2, 0, 1, 2], #[2, 0, 0, 0, 1], #[1, 2, 0, 2, 0], #[2, 2, 0, 1, 0], #[1, 2, 2, 1, 1]]⟩,
  ⟨#[0, 1, 2, 6, 8], #[#[1, 2, 2, 0, 1], #[1, 2, 0, 1, 2], #[0, 1, 0, 2, 2], #[1, 0, 0, 2, 2], #[0, 2, 2, 2, 0]]⟩,
  emptyCertificate,
  ⟨#[0, 1, 2, 3, 4], #[#[0, 2, 2, 1, 0], #[2, 2, 1, 2, 2], #[2, 1, 2, 2, 2], #[1, 2, 2, 2, 0], #[1, 0, 0, 0, 2]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate
]

def graph3 : Array (Array Nat) := #[
  #[0, 1, 0, 2, 1, 1, 0, 2, 2, 1, 2],
  #[1, 0, 0, 1, 2, 1, 1, 2, 2, 0, 2],
  #[0, 0, 0, 2, 0, 1, 0, 0, 2, 0, 2],
  #[2, 1, 2, 0, 1, 1, 2, 0, 2, 1, 0],
  #[1, 2, 0, 1, 0, 0, 2, 0, 0, 1, 2],
  #[1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0],
  #[0, 1, 0, 2, 2, 1, 0, 1, 0, 1, 2],
  #[2, 2, 0, 0, 0, 1, 1, 0, 1, 1, 0],
  #[2, 2, 2, 2, 0, 1, 0, 1, 0, 2, 0],
  #[1, 0, 0, 1, 1, 0, 1, 1, 2, 0, 1],
  #[2, 2, 2, 0, 2, 0, 2, 0, 0, 1, 0]
]
def certificates3 : Array CutCertificate := #[
  emptyCertificate,
  ⟨#[3, 5], #[#[1, 2], #[2, 2]]⟩,
  ⟨#[0, 5], #[#[1, 2], #[1, 0]]⟩,
  ⟨#[4, 5, 6, 7], #[#[1, 2, 1, 2], #[0, 0, 1, 0], #[1, 2, 2, 1], #[0, 2, 2, 2]]⟩,
  ⟨#[0, 1, 2, 3], #[#[1, 0, 1, 0], #[2, 0, 2, 2], #[1, 1, 2, 2], #[2, 0, 1, 2]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  ⟨#[0, 1, 3], #[#[1, 1, 2], #[2, 2, 0], #[2, 0, 1]]⟩,
  ⟨#[2, 3, 4, 5, 6], #[#[2, 1, 0, 1, 2], #[2, 1, 0, 2, 0], #[2, 2, 2, 2, 1], #[1, 2, 1, 0, 2], #[2, 0, 1, 0, 2]]⟩,
  ⟨#[0, 1, 4, 5, 6], #[#[1, 0, 2, 1, 1], #[0, 0, 0, 2, 2], #[1, 2, 0, 1, 2], #[1, 0, 0, 0, 0], #[1, 1, 1, 2, 0]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate
]

def graph4 : Array (Array Nat) := #[
  #[0, 1, 1, 2, 0, 2, 1, 1, 2, 0, 1],
  #[1, 0, 2, 2, 2, 2, 1, 1, 2, 1, 2],
  #[1, 2, 0, 2, 2, 1, 2, 2, 2, 0, 0],
  #[2, 2, 2, 0, 0, 2, 2, 2, 0, 1, 2],
  #[0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0],
  #[2, 2, 1, 2, 1, 0, 1, 1, 2, 2, 1],
  #[1, 1, 2, 2, 0, 1, 0, 1, 0, 0, 2],
  #[1, 1, 2, 2, 0, 1, 1, 0, 0, 0, 1],
  #[2, 2, 2, 0, 0, 2, 0, 0, 0, 2, 2],
  #[0, 1, 0, 1, 0, 2, 0, 0, 2, 0, 2],
  #[1, 2, 0, 2, 0, 1, 2, 1, 2, 2, 0]
]
def certificates4 : Array CutCertificate := #[
  emptyCertificate,
  ⟨#[1], #[#[1]]⟩,
  ⟨#[0], #[#[1]]⟩,
  ⟨#[2, 3], #[#[2, 1], #[1, 1]]⟩,
  ⟨#[0, 1, 7, 8, 9], #[#[1, 2, 2, 2, 1], #[0, 0, 2, 0, 0], #[2, 1, 2, 1, 0], #[1, 1, 1, 1, 1], #[0, 1, 0, 0, 1]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  ⟨#[0, 1, 2, 5], #[#[0, 0, 1, 1], #[1, 2, 0, 1], #[1, 1, 0, 0], #[1, 2, 2, 1]]⟩,
  ⟨#[1, 2, 3, 5, 6], #[#[1, 0, 1, 2, 1], #[2, 2, 2, 2, 1], #[2, 1, 1, 1, 0], #[0, 1, 2, 2, 1], #[0, 0, 0, 2, 2]]⟩,
  ⟨#[0, 2, 3, 4, 5], #[#[0, 0, 0, 1, 1], #[0, 2, 0, 0, 1], #[0, 1, 2, 0, 1], #[2, 2, 2, 2, 1], #[0, 1, 2, 2, 1]]⟩,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate,
  emptyCertificate
]

def graph (k : Overlap) : Array (Array Nat) :=
  #[graph0, graph1, graph2, graph3, graph4][k.val]!

def certificate (k : Overlap) (mask : Mask) : CutCertificate :=
  (#[certificates0, certificates1, certificates2, certificates3, certificates4][k.val]!)[mask.val]?.getD emptyCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- For every nonempty smaller-side block union, the recorded graph has a full rank minor. -/
theorem groupedCuts_have_verified_minors :
    ∀ (k : Overlap) (mask : Mask), 0 < (leftSites k mask).length →
      (leftSites k mask).length ≤ 5 →
      ValidMinor (graph k) (leftSites k mask) (certificate k mask) := by
  decide +kernel

end AME113Results.ThreeCopy
