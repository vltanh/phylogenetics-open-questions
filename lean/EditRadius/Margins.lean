module

public import EditRadius.Space
public import EditRadius.Breaks

@[expose] public noncomputable section

namespace EditRadius

open Finset

def boundaryHit (W : Word) (r : ℕ) (e : Event) :=
  e.pos ≤ edge W r (tile W r e)+3*H r ∨
    edge W r (tile W r e+1) ≤ e.pos+3*H r

theorem nearby_labels {W : Word} {r : ℕ} {K : Finset ℕ} {m : List Event} {s t : Event}
    (block : RunOf Event.pos (3*H r) s t m) (size : m.length ≤ r)
    (hw : ∀ e ∈ m, e.pos ≤ W.length) (elig : ∀ e ∈ m, tile W r e ∈ K)
    (near : ∃ e ∈ m, boundaryHit W r e) :
    ∀ e ∈ m, (false,e.pos) ∈ labels W r K := by
  obtain ⟨_, _, bounds, span⟩ := block.ends
  have reach : t.pos ≤ s.pos + 6*H r*r := by
    rw [show 2*(3*H r) = 6*H r by omega] at span
    exact span.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _)
  obtain ⟨e, he, hit⟩ := near
  have lo : edge W r (tile W r e) ≤ e.pos := seg_first ..
  have hi : e.pos ≤ edge W r (tile W r e+1) := seg_last (hw e he)
  have := bounds e he
  intro f hf
  have := bounds f hf
  rcases hit with left | right
  · refine fixed_label (elig e he) (.inl rfl) ?_ ?_ <;> unfold endMargin <;> omega
  · refine fixed_label (elig e he) (.inr rfl) ?_ ?_ <;> unfold endMargin <;> omega

theorem interior_tile {W : Word} {r : ℕ} {m : List Event} {s t : Event}
    (block : RunOf Event.pos (3*H r) s t m) (order : m.Pairwise (fun e f => e.pos ≤ f.pos))
    (deep : ∀ e ∈ m, ¬boundaryHit W r e) :
    let k := tile W r s
    edge W r k+3*H r < s.pos ∧ t.pos+3*H r < edge W r (k+1) ∧
      cycleLen W r k ∈ shortPeriods W r (edge W r k) (edge W r (k+1)) := by
  simp only [boundaryHit, not_or, not_le] at deep
  let P (e : Event) := tile W r e = tile W r s
  have uniform : ∀ e ∈ m, P s ↔ P e := by
    apply block.constant _ order
    intro e he f hf le gap
    have same : tile W r e = tile W r f := by
      by_contra ne
      have between : edge W r (tile W r e+1) ≤ edge W r (tile W r f) :=
        edge_mono W r (lt_of_le_of_ne (seg_mono W r le) ne)
      have := (deep e he).2
      have := (deep f hf).1
      omega
    unfold P
    rw [same]
  obtain ⟨hs, ht, bounds, _⟩ := block.ends
  have same : tile W r t = tile W r s := (uniform t ht).mp rfl
  have lo := (deep s hs).1
  have hi := (deep t ht).2
  rw [same] at hi
  refine ⟨lo, hi, cycle_spec ?_⟩
  have width : B r ≤ H r := by
    rw [B, H, sq]
    exact Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right _ (by unfold D; omega))
  have := (bounds t ht).1
  omega

end EditRadius
