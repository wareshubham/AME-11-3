import Std

/-! A rational witness for the grouped relaxation in `proofs/grouped-branches.md`. -/

namespace AME113Results

abbrev Branch := Fin 3
abbrev SupportWeight := Fin 11

/-- Pascal's recurrence, with zero outside the binomial triangle. -/
private def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

def groupedGram (a b : SupportWeight → Rat) (w : SupportWeight) (i j k l : Branch) : Rat :=
  (if i = j ∧ k = l then a w else 0) + (if i = k ∧ j = l then b w else 0)

private def contractCoefficient (a : SupportWeight → Rat) (s : SupportWeight) : Rat :=
  (List.ofFn fun w : SupportWeight => (binomial s.val w.val : Rat) * a w).sum / 3 ^ s.val

/-- The binomial transformation of the Gram, applied to its two coefficients. -/
def groupedContraction (a b : SupportWeight → Rat) (s : SupportWeight) (i j k l : Branch) : Rat :=
  (if i = j ∧ k = l then contractCoefficient a s else 0) +
    (if i = k ∧ j = l then contractCoefficient b s else 0)

def groupedTrace (a b : SupportWeight → Rat) (w : SupportWeight) : Rat :=
  (List.ofFn fun i : Branch => (List.ofFn fun j : Branch => groupedGram a b w i i j j).sum).sum

/-- The scalar and traceless sectors encode positivity and rank for these two-parameter Grams. -/
def GroupedBranchRelaxation (a b : SupportWeight → Rat) : Prop :=
  (∀ w, 0 ≤ b w ∧ 0 ≤ 3 * a w + b w ∧
    (if 0 < b w then 8 else 0) + (if 0 < 3 * a w + b w then 1 else 0) ≤ (8 : Nat) ^ w.val) ∧
  (∀ i j k l, groupedGram a b 0 i j k l = if i = j ∧ k = l then 1 else 0) ∧
  (∀ w, 1 ≤ w.val → w.val ≤ 4 → ∀ i j k l, groupedGram a b w i j k l = 0) ∧
  groupedTrace a b 5 = 0 ∧
  (∀ s i j k l, groupedContraction a b s i j k l =
    groupedContraction a b s.rev l j k i)

def witnessA (w : SupportWeight) : Rat :=
  (#[1, 0, 0, 0, 0, -1/4, 1/2, 3/4, -7, 49/2, -63] : Array Rat)[w.val]!

def witnessB (w : SupportWeight) : Rat :=
  (#[0, 0, 0, 0, 0, 3/4, 9/2, 135/4, 291, 4509/2, 18225] : Array Rat)[w.val]!

private theorem witness_sectors : ∀ w : SupportWeight,
    0 ≤ witnessB w ∧ 0 ≤ 3 * witnessA w + witnessB w ∧
      (if 0 < witnessB w then 8 else 0) +
        (if 0 < 3 * witnessA w + witnessB w then 1 else 0) ≤ (8 : Nat) ^ w.val := by
  decide +kernel

private theorem witness_erasure : ∀ w : SupportWeight, 1 ≤ w.val → w.val ≤ 4 →
    witnessA w = 0 ∧ witnessB w = 0 := by decide +kernel

private theorem witness_contractions : ∀ s : SupportWeight,
    contractCoefficient witnessA s = contractCoefficient witnessB s.rev ∧
    contractCoefficient witnessB s = contractCoefficient witnessA s.rev := by
  decide +kernel

/-- The same rational arrays meet all grouped constraints, including the 891 contractions. -/
theorem groupedBranchRelaxation_witness : GroupedBranchRelaxation witnessA witnessB := by
  refine ⟨witness_sectors, ?_, ?_, ?_, ?_⟩
  · intro i j k l
    have ha : witnessA 0 = 1 := by decide
    have hb : witnessB 0 = 0 := by decide
    simp [groupedGram, ha, hb, Rat.add_zero]
  · intro w hw₁ hw₄ i j k l
    obtain ⟨ha, hb⟩ := witness_erasure w hw₁ hw₄
    simp [groupedGram, ha, hb, Rat.add_zero]
  · decide +kernel
  · intro s i j k l
    obtain ⟨hab, hba⟩ := witness_contractions s
    have hr₁ : (l = j ∧ k = i) ↔ (i = k ∧ j = l) :=
      ⟨fun ⟨h, g⟩ => ⟨g.symm, h.symm⟩, fun ⟨h, g⟩ => ⟨g.symm, h.symm⟩⟩
    have hr₂ : (l = k ∧ j = i) ↔ (i = j ∧ k = l) :=
      ⟨fun ⟨h, g⟩ => ⟨g.symm, h.symm⟩, fun ⟨h, g⟩ => ⟨g.symm, h.symm⟩⟩
    simp only [groupedContraction, hr₁, hr₂, ← hab, ← hba]
    exact Rat.add_comm _ _

theorem groupedBranchRelaxation_exists : ∃ a b, GroupedBranchRelaxation a b :=
  ⟨witnessA, witnessB, groupedBranchRelaxation_witness⟩

/-- A changed weight-five trace sector fails the same verification conditions. -/
theorem groupedBranchRelaxation_rejects_changed_trace :
    ¬ GroupedBranchRelaxation (fun w => if w = 5 then 0 else witnessA w) witnessB := by
  intro h
  have hbad : groupedTrace (fun w => if w = 5 then 0 else witnessA w) witnessB 5 ≠ 0 := by
    decide +kernel
  exact hbad h.2.2.2.1

end AME113Results
