module

public import EditRadius.Span
public import EditRadius.Repeat

@[expose] public noncomputable section

namespace EditRadius

open Finset

def parallelAt (i j : ℕ) (e f : Event) :=
  e.pos+j = f.pos+i ∧ e.read = f.read ∧ e.emit = f.emit

theorem translated_write {W : Word} {i j : ℕ} {s t : List Event}
    (h : List.Forall₂ (parallelAt i j) s t) :
    write i W s = write j W t := by
  induction s generalizing W i j t with
  | nil =>
    rw [List.forall₂_nil_left_iff.mp h]
    rfl
  | cons e s ih =>
    obtain ⟨f, t, ⟨pos, read, emit⟩, tail, rfl⟩ := List.forall₂_cons_left_iff.mp h
    have next : advance e + j = advance f + i := by
      unfold advance
      rw [read]
      omega
    have rest : List.Forall₂ (parallelAt (advance e) (advance f)) s t := by
      refine tail.imp ?_
      rintro a b ⟨hpos, bits⟩
      exact ⟨by omega, bits⟩
    rw [write, write, emit, show e.pos-i = f.pos-j by omega,
      show advance e-i = advance f-j by omega, ih rest]

theorem translated_piece {W : Word} {a b p i j k l : ℕ} {s t : List Event}
    (hp : 0 < p) (per : windowPeriod (glyph W) a (b-a) p) (hb : b ≤ W.length)
    (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b)
    (hk : a ≤ k) (hkl : k ≤ l) (hl : l ≤ b)
    (zi : (i-a)%p = 0) (zk : (k-a)%p = 0) (len : j-i = l-k)
    (h : List.Forall₂ (parallelAt i k) s t) :
    part W i j s = part W k l t := by
  have same := period_slice (l := j-i) hp per hb hi (by omega) hk (by omega) (zi.trans zk.symm)
  rw [Nat.add_sub_of_le hij, len, Nat.add_sub_of_le hkl] at same
  unfold part
  rw [same]
  exact translated_write h

end EditRadius
