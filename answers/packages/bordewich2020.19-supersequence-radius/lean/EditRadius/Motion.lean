module

public import EditRadius.Colors

@[expose] public noncomputable section

namespace EditRadius

open Finset

def xcoord (d : Duo) := d.1.pos

structure Motion (W : Word) (r : ℕ) (z : List Event) (s t : Duo)
    (m : List Duo) (a b p : ℕ) : Prop where
  hp : p ∈ shortPeriods W r a b
  least : p = sInf (shortPeriods W r a b)
  hw : b ≤ W.length
  first : a+3*H r < s.1.pos
  last : t.1.pos+3*H r < b
  start : a+3*H r < s.2.pos
  stop : t.2.pos+3*H r < b
  phase : (s.1.pos-a)%p = (s.2.pos-a)%p
  order : s.1.pos ≤ t.1.pos
  order' : s.2.pos ≤ t.2.pos
  sizes : t.1.pos-s.1.pos = t.2.pos-s.2.pos
  reach : ∀ d ∈ m, (s.1.pos ≤ d.1.pos ∧ d.1.pos ≤ t.1.pos) ∧
    (s.2.pos ≤ d.2.pos ∧ d.2.pos ≤ t.2.pos) ∧
    d.1.pos+s.2.pos = d.2.pos+s.1.pos ∧ d.1.read = d.2.read
  away : ∀ e ∈ z, e.pos+3*H r < s.1.pos ∨ t.1.pos+3*H r < e.pos

private theorem run_translation {W : Word} {r : ℕ} {s t : Duo} {m : List Duo}
    (block : RunOf xcoord (3*H r) s t m) (pairs : m.Pairwise (follows W r)) :
    ∀ d ∈ m, d.1.pos+s.2.pos = d.2.pos+s.1.pos := by
  let P := fun d : Duo => d.1.pos+s.2.pos = d.2.pos+s.1.pos
  have uniform : ∀ d ∈ m, P s ↔ P d := by
    apply block.constant (follows W r) pairs
    intro e _ f _ link gap
    have := gap_coord link
    unfold xcoord at gap
    unfold P
    omega
  exact fun d hd => (uniform d hd).mp (Nat.add_comm _ _)

/-- A gap of at most `6*H r` cannot cross a boundary if its endpoints
each lie more than `3*H r` inside their segments. -/
private theorem run_segment {W : Word} {r : ℕ} {s t : Duo} {m : List Duo}
    (block : RunOf xcoord (3*H r) s t m) (pairs : m.Pairwise (follows W r))
    (margins : ∀ d ∈ m, edge W r (tile W r d.1)+3*H r < d.1.pos ∧
      d.1.pos+3*H r < edge W r (tile W r d.1+1)) :
    ∀ d ∈ m, tile W r d.1 = tile W r s.1 := by
  let P := fun d : Duo => tile W r d.1 = tile W r s.1
  have uniform : ∀ d ∈ m, P s ↔ P d := by
    apply block.constant (follows W r) pairs
    intro e he f hf link gap
    have order : tile W r e.1 ≤ tile W r f.1 := seg_mono W r link.1
    have same : tile W r e.1 = tile W r f.1 := by
      by_contra ne
      have between : edge W r (tile W r e.1+1) ≤ edge W r (tile W r f.1) :=
        edge_mono W r (lt_of_le_of_ne order ne)
      have := (margins e he).2
      have := (margins f hf).1
      unfold xcoord at gap
      omega
    unfold P
    rw [same]
  exact fun d hd => (uniform d hd).mp rfl

/-- Lemma `lem:motion`. A block whose first coordinate moves translates within one
periodic segment, and row events avoid its source span and margins. -/
theorem motion {W : Word} {r : ℕ} {z : List Event} {s t : Duo} {m : List Duo}
    (ok : coupled W r z m) (fix : fixedSegments W r m)
    (hw : ∀ d ∈ m, d.1.pos ≤ W.length ∧ d.2.pos ≤ W.length)
    (block : RunOf xcoord (3*H r) s t m) (ne : s.1.pos ≠ s.2.pos) :
    ∃ a b p, Motion W r z s t m a b p := by
  obtain ⟨hs, ht, bounds, _⟩ := block.ends
  unfold xcoord at bounds
  have shift := run_translation block ok.2
  have moved (d : Duo) (hd : d ∈ m) : d.1.pos ≠ d.2.pos := by
    have := shift d hd
    omega
  have pinned (d : Duo) (hd : d ∈ m) :=
    pin_position (ok.1 d hd).2 (fix d hd) (hw d hd).1 (hw d hd).2 (moved d hd)
  have same := run_segment block ok.2 fun d hd => ⟨(pinned d hd).1, (pinned d hd).2.1⟩
  obtain ⟨first, _, start, _, per, phase⟩ := pinned s hs
  obtain ⟨_, last, _, stop, _⟩ := pinned t ht
  rw [same t ht] at last stop
  have order := (bounds t ht).1
  have ends := shift t ht
  refine ⟨_, _, _, per, rfl, edge_le .., first, last, start, stop, phase, order,
    by omega, by omega, ?_, ?_⟩
  · intro d hd
    have span := bounds d hd
    have trans := shift d hd
    exact ⟨span, by omega, trans, (mark_flags (ok.1 d hd).2).1⟩
  · intro e he
    by_contra! near
    obtain ⟨d, hd, lo, hi⟩ := block.dense e.pos near.1 near.2
    unfold xcoord at lo hi
    exact moved d hd ((ok.1 d hd).1.coord e he (by omega) (by omega))

end EditRadius
