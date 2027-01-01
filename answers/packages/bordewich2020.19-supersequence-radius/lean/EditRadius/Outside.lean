module

public import EditRadius.Saving
public import EditRadius.Common

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Outside (W T : Word) (A : Finset ℕ) (l m u : List Event) (r a b y : ℕ) : Prop where
  ab : a ≤ b
  last : b ≤ finalSeg W r
  f : Fences W A l m u (edge W r (a-G r)) (edge W r a)
    (edge W r (b+1)) (edge W r (b+1+G r))
  copy : Stretch W T (edge W r (a-G r)) (edge W r (b+1+G r)) y
  band : edge W r (a-G r) ≤ y+2*r ∧ y ≤ edge W r (a-G r)+2*r
  left : a < G r → l = [] ∧ y = 0
  right : finalSeg W r < b+G r →
    u = [] ∧ y+(edge W r (b+1+G r)-edge W r (a-G r)) = T.length

/-- An event finishes within its segment, including an insertion at the word endpoint. -/
private theorem finish_in_segment {W : Word} {e : Event} (r : ℕ) (he : advance e ≤ W.length) :
    advance e ≤ edge W r (seg W r e.pos+1) := by
  rcases seg_spec W r e.pos with last | before
  · rw [last, edge_last]
    exact he
  exact (Nat.add_le_add_left (Bool.toNat_le e.read) e.pos).trans before

/-- Lemma `lem:outside`. The outer segment boundaries enclose a copied interval of the row
and separate the middle script from the surrounding events. -/
theorem exterior {W : Word} {A : Finset ℕ} {l m u z : List Event} {r a b : ℕ}
    (hs : legal W.length A 0 (l++m++u)) (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (ab : a ≤ b) (last : b ≤ finalSeg W r)
    (left : ∀ e ∈ l, seg W r e.pos + G r < a)
    (mid : ∀ e ∈ m, a ≤ seg W r e.pos ∧ seg W r e.pos ≤ b)
    (right : ∀ e ∈ u, b + G r < seg W r e.pos)
    (away : ∀ e ∈ z, seg W r e.pos + G r < a ∨ b + G r < seg W r e.pos) :
    ∃ y, Outside W (write 0 W z) A l m u r a b y := by
  have before (e : Event) (h : seg W r e.pos + G r < a) :
      e.pos < edge W r (a-G r) :=
    seg_bound (by omega) (by omega)
  have after (e : Event) (h : b + G r < seg W r e.pos) :
      edge W r (b+1+G r) ≤ e.pos :=
    (edge_mono W r (show b+1+G r ≤ seg W r e.pos by omega)).trans (seg_first ..)
  obtain ⟨hlm, hu, _⟩ := legal_split.mp hs
  obtain ⟨hl, hm, _⟩ := legal_split.mp hlm
  have f : Fences W A l m u (edge W r (a-G r)) (edge W r a)
      (edge W r (b+1)) (edge W r (b+1+G r)) := by
    refine ⟨edge_mono W r (Nat.sub_le _ _), edge_mono W r (by omega),
      edge_mono W r (Nat.le_add_right _ _), edge_le ..,
      legal_restrict hl ?_, legal_restrict hm ?_, legal_restrict hu ?_⟩
    · intro e he
      exact ⟨Nat.zero_le _, (Nat.add_le_add_left (Bool.toNat_le e.read) e.pos).trans
        (before e (left e he))⟩
    · intro e he
      obtain ⟨lo, hi⟩ := mid e he
      have finish := finish_in_segment r ((legal_iff.mp hm).1 e he).2.1
      exact ⟨(edge_mono W r lo).trans (seg_first ..),
        finish.trans (edge_mono W r (Nat.succ_le_succ hi))⟩
    · intro e he
      exact ⟨after e (right e he), ((legal_iff.mp hu).1 e he).2.1⟩
  obtain ⟨y, copy, low, high, start, stop⟩ :=
    clear_copy (f.ia.trans (f.ab.trans f.bj)) f.jw hz
      (fun e he => (away e he).imp (before e) (after e))
  refine ⟨y, ab, last, f, copy, by omega, ?_, ?_⟩
  · intro h
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_, start ?_⟩
    · intro e he
      have := left e he
      omega
    · rw [Nat.sub_eq_zero_of_le h.le, edge]
  · intro h
    have noRight (e : Event) : ¬ b + G r < seg W r e.pos :=
      not_lt_of_ge ((seg_le W r e.pos).trans h.le)
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr (fun e he => noRight e (right e he)),
      stop ?_ ?_⟩
    · exact le_antisymm f.jw ((edge_last W r).ge.trans (edge_mono W r (by omega)))
    · exact fun e he => before e ((away e he).resolve_right (noRight e))

end EditRadius
