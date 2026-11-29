import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

namespace Ame11_3.TwoQutritWeyl

abbrev Ray := Fin 40
abbrev Label := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- The projective representatives in which the first nonzero entry is one.
Coordinates are ordered as two shift labels followed by two phase labels. -/
def label (r : Ray) : Label :=
  if r.val < 27 then (1, Fin.ofNat' 3 r.val, Fin.ofNat' 3 (r.val / 3), Fin.ofNat' 3 (r.val / 9))
  else if r.val < 36 then (0, 1, Fin.ofNat' 3 (r.val - 27), Fin.ofNat' 3 ((r.val - 27) / 3))
  else if r.val < 39 then (0, 0, 1, Fin.ofNat' 3 (r.val - 36))
  else (0, 0, 0, 1)

private def neg (v : Label) : Label :=
  (-v.1, -v.2.1, -v.2.2.1, -v.2.2.2)

private def add (u v : Label) : Label :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)

def pairing (u v : Label) : Fin 3 :=
  u.1 * v.2.2.1 + u.2.1 * v.2.2.2 - (v.1 * u.2.2.1 + v.2.1 * u.2.2.2)

private def rays : List Ray := List.finRange 40

/-- The four projective directions of the span of two distinct rays. -/
def spanRays (u v : Ray) : List Ray :=
  let a := label u
  let b := label v
  let plus := add a b
  let minus := add a (neg b)
  rays.filter fun r =>
    r == u || r == v || label r == plus || label r == neg plus ||
      label r == minus || label r == neg minus

/-- The projective lines of the two-qutrit symplectic space. -/
def commutingPlanes : List (List Ray) :=
  (rays.flatMap fun u =>
    (rays.filter fun v => u < v && pairing (label u) (label v) == 0).map (spanRays u)
  ).eraseDups

/-- Search for a hitting set of at most the given size. If a plane remains,
every hitting set contains one of its points. Each point hits at most four planes. -/
private def canHit : ℕ → List (List Ray) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, line :: lines =>
    if (line :: lines).length > 4 * (n + 1) then false
    else line.any fun r => canHit n (lines.filter fun other => !other.contains r)

private theorem canHit_of_hits (n : ℕ) (lines : List (List Ray)) (zeros : Finset Ray)
    (hcard : zeros.card ≤ n) (hhits : ∀ l ∈ lines, ∃ r ∈ l, r ∈ zeros)
    (hdegree : ∀ r, (lines.filter fun l => l.contains r).length ≤ 4) :
    canHit n lines = true ∧ lines.length ≤ 4 * n := by
  induction n generalizing lines zeros with
  | zero =>
    cases lines with
    | nil => simp [canHit]
    | cons l ls =>
      obtain ⟨r, _, hr⟩ := hhits l (by simp)
      have hzero := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      simp [hzero] at hr
  | succ n ih =>
    cases lines with
    | nil => simp [canHit]
    | cons l ls =>
      obtain ⟨r, hrl, hrz⟩ := hhits l (by simp)
      let remaining := ls.filter fun other => !other.contains r
      have hsub : List.Sublist remaining (l :: ls) :=
        List.filter_sublist.trans (List.sublist_cons_self l ls)
      have hrem_hits : ∀ other ∈ remaining, ∃ t ∈ other, t ∈ zeros.erase r := by
        intro other hother
        have ⟨hm, hm'⟩ := List.mem_filter.mp hother
        obtain ⟨t, ht, htz⟩ := hhits other (by simp [hm])
        refine ⟨t, ht, Finset.mem_erase.mpr ⟨?_, htz⟩⟩
        rintro rfl
        simp [ht] at hm'
      have hrem_degree (t : Ray) : (remaining.filter fun l => l.contains t).length ≤ 4 :=
        ((hsub.filter _).length_le).trans (hdegree t)
      have hrem_card : (zeros.erase r).card ≤ n := by
        rw [Finset.card_erase_of_mem hrz]
        omega
      obtain ⟨hcheck, hlen⟩ := ih _ _ hrem_card hrem_hits hrem_degree
      have hpart := List.length_eq_length_filter_add (l := l :: ls) (fun other => other.contains r)
      have hpart' : (l :: ls).length =
          ((l :: ls).filter fun other => other.contains r).length + remaining.length := by
        simpa [List.filter_cons, hrl, remaining] using hpart
      have hbound : (l :: ls).length ≤ 4 * (n + 1) := by
        have := hdegree r
        omega
      refine ⟨?_, hbound⟩
      simp only [canHit, if_neg (Nat.not_lt.mpr hbound), List.any_eq_true]
      exact ⟨r, hrl, hcheck⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- There are 40 planes and four directions in each one. -/
theorem commutingPlanes_shape :
    commutingPlanes.length = 40 ∧ commutingPlanes.all (fun line => line.length == 4) = true := by
  decide +kernel

/-- A zero set of size at most ten leaves a complete commuting plane. -/
theorem exists_plane_disjoint_of_card_le_ten (zeros : Finset Ray) (h : zeros.card ≤ 10) :
    ∃ l ∈ commutingPlanes, ∀ r ∈ l, r ∉ zeros := by
  classical
  have hdegree : ∀ r : Ray, (commutingPlanes.filter fun l => l.contains r).length ≤ 4 := by
    decide +kernel
  have hcheck : canHit 10 commutingPlanes = false := by decide +kernel
  by_contra! hno
  rw [(canHit_of_hits 10 commutingPlanes zeros h hno hdegree).1] at hcheck
  contradiction

/-- Eleven arbitrary rays can meet every plane. This is a statement about
subsets of rays, with no assumption that they are the zeros of a pure state. -/
theorem eleven_ray_cover :
    let zeros : List Ray := [0, 1, 12, 13, 14, 4, 5, 6, 8, 29, 36]
    zeros.Nodup ∧ zeros.length = 11 ∧
      commutingPlanes.all (fun l => l.any zeros.contains) = true := by
  decide +kernel

end Ame11_3.TwoQutritWeyl
