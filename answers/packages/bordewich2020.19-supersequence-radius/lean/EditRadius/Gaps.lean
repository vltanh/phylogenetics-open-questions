module

public import EditRadius.Visibility

@[expose] public noncomputable section

namespace EditRadius

open Finset

def follows (W : Word) (r : ℕ) (c d : Duo) :=
  c.1.pos ≤ d.1.pos ∧ c.2.pos ≤ d.2.pos ∧
    cap r (tile W r d.1 - tile W r c.1) = cap r (tile W r d.2 - tile W r c.2) ∧
    cap r (d.1.pos-c.1.pos) = cap r (d.2.pos-c.2.pos)

private theorem cap_gap {a b c : ℕ} (r : ℕ) (ab : a ≤ b) (bc : b ≤ c) :
    cap r (c-a) = cap r ((cap r (b-a)).val + (cap r (c-b)).val) := by
  apply Fin.ext
  simp only [cap]
  omega

private theorem compose_gap {r a b c i j k : ℕ} (ab : a ≤ b) (bc : b ≤ c)
    (ij : i ≤ j) (jk : j ≤ k) (h : cap r (b-a) = cap r (j-i))
    (g : cap r (c-b) = cap r (k-j)) : cap r (c-a) = cap r (k-i) := by
  rw [cap_gap r ab bc, cap_gap r ij jk, h, g]

theorem gap_trans {W : Word} {r : ℕ} {x y z : Duo}
    (h : follows W r x y) (g : follows W r y z) : follows W r x z := by
  obtain ⟨ha, hb, tiles, coords⟩ := h
  obtain ⟨ga, gb, tiles', coords'⟩ := g
  exact ⟨ha.trans ga, hb.trans gb,
    compose_gap (seg_mono W r ha) (seg_mono W r ga)
      (seg_mono W r hb) (seg_mono W r gb) tiles tiles',
    compose_gap ha ga hb gb coords coords'⟩

theorem gap_read {W : Word} {r : ℕ} {c d : Duo}
    (h1 : c.1.pos ≤ d.1.pos) (h2 : c.2.pos ≤ d.2.pos)
    (h : shape (partitionGrid W r) r W (some c.1) d.1 =
      shape (partitionGrid W r) r W (some c.2) d.2) :
    follows W r c d := by
  exact ⟨h1, h2, congrArg (fun t : Shape r => t.2.2 5) h,
    congrArg (fun t : Shape r => t.2.2 6) h⟩

private theorem small_gap {r a b i j limit : ℕ} (ab : a ≤ b) (ij : i ≤ j)
    (eq : cap r (b-a) = cap r (j-i)) (lt : limit < radix r - 1) :
    (a + limit < b ∧ i + limit < j) ∨ b + i = j + a := by
  have same := congrArg Fin.val eq
  simp only [cap] at same
  omega

theorem gap_coord {W : Word} {r : ℕ} {c d : Duo} (h : follows W r c d) :
    (c.1.pos + 6*H r < d.1.pos ∧ c.2.pos + 6*H r < d.2.pos) ∨
      d.1.pos + c.2.pos = d.2.pos + c.1.pos := by
  exact small_gap h.1 h.2.1 h.2.2.2 (by unfold radix; omega)

theorem gap_segment {W : Word} {r : ℕ} {c d : Duo} (h : follows W r c d) :
    (tile W r c.1 + 4*G r < tile W r d.1 ∧ tile W r c.2 + 4*G r < tile W r d.2) ∨
      tile W r d.1 + tile W r c.2 = tile W r d.2 + tile W r c.1 := by
  exact small_gap (seg_mono W r h.1) (seg_mono W r h.2.1) h.2.2.1 (by unfold radix; omega)

end EditRadius
