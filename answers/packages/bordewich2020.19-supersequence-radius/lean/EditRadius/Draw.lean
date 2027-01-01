module

public import EditRadius.Occurrence
public import EditRadius.Relocate

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem draw_earlier {W : Word} {r i j : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) (le : j ≤ i) (c : ℕ → ℕ) :
    draw W r J c j ss xs = sl W j i ++ draw W r J c i ss xs := by
  sorry

theorem shift_draw {W : Word} {r i x y k : ℕ} {J : Finset Start} {s : Slot}
    (hx : allowedStart W r J i k s x) (hy : allowedStart W r J i k s y)
    (le : x ≤ y) (c : ℕ) :
    sl W i x ++ pureSlot W r J k s c ++ sl W (x+s.width) (y+s.width) =
      sl W i y ++ pureSlot W r J k s c := by
  sorry

theorem draw_same {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs ys : List ℕ}
    (hx : placed W r J i ss xs) (hy : placed W r J i ss ys) (c : ℕ → ℕ) :
    draw W r J c i ss xs = draw W r J c i ss ys := by
  sorry

end EditRadius
