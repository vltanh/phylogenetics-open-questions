module

public import EditRadius.Span
public import EditRadius.Echo

@[expose] public noncomputable section

namespace EditRadius

open Finset

def spot (W : Word) (i : ℕ) (s : List Event) (h : ℕ) := (part W 0 i s).length+(h-i)

theorem spot_band {W : Word} {i h : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ h) (hw : h ≤ W.length) (hs : legal i A 0 s) :
    h ≤ spot W i s h + s.length ∧ spot W i s h ≤ h + s.length := by
  sorry

theorem part_more {W : Word} {i j k : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ j) (hj : j ≤ k) (hw : k ≤ W.length) (hs : legal j A i s) :
    part W i k s = part W i j s ++ sl W j k := by
  sorry

theorem part_earlier {W : Word} {i j k : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ j) (hj : j ≤ k) (hw : k ≤ W.length) (hs : legal k A j s) :
    part W i k s = sl W i j ++ part W j k s := by
  sorry

theorem spot_len {W : Word} {i h : ℕ} {s : List Event} {A : Finset ℕ}
    (hi : i ≤ h) (hw : h ≤ W.length) (hs : legal i A 0 s) :
    spot W i s h = (part W 0 h s).length := by
  sorry

theorem output_three {W : Word} {i j : ℕ} {l m u : List Event} {A : Finset ℕ}
    (h : i ≤ j) (hw : j ≤ W.length)
    (hl : legal i A 0 l) (hm : legal j A i m) (hu : legal W.length A j u) :
    write 0 W (l++m++u) = part W 0 i l ++ part W i j m ++ part W j W.length u := by
  sorry

theorem gap_copy {W : Word} {i j : ℕ} {l u : List Event} {A : Finset ℕ}
    (h : i ≤ j) (hw : j ≤ W.length) (hl : legal i A 0 l) (hu : legal W.length A j u) :
    Stretch W (write 0 W (l++u)) i j ((part W 0 i l).length) := by
  sorry

structure Fences (W : Word) (A : Finset ℕ) (l m u : List Event) (i a b j : ℕ) : Prop where
  ia : i ≤ a
  ab : a ≤ b
  bj : b ≤ j
  jw : j ≤ W.length
  hl : legal i A 0 l
  hm : legal b A a m
  hu : legal W.length A j u

theorem Fences.widen {W : Word} {A : Finset ℕ} {l m u : List Event} {i a b j h k : ℕ}
    (f : Fences W A l m u i a b j) (h1 : i ≤ h) (h2 : h ≤ a) (k1 : b ≤ k) (k2 : k ≤ j) :
    legal h A 0 l ∧ legal k A h m ∧ legal W.length A k u := by
  sorry

theorem Fences.copies {W : Word} {A : Finset ℕ} {l m u : List Event} {i a b j : ℕ}
    (f : Fences W A l m u i a b j) :
    Stretch W (write 0 W (l++m++u)) i a (spot W i l i) ∧
    Stretch W (write 0 W (l++m++u)) b j (spot W b (l++m) b) := by
  sorry

end EditRadius
