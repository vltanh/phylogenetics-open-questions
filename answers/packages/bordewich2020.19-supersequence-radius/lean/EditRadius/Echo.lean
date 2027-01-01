module

public import EditRadius.Quiet

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Stretch (W X : Word) (i j x : ℕ) : Prop where
  bound : x + (j-i) ≤ X.length
  eq : sl X x (x+(j-i)) = sl W i j

theorem Stretch.inner {W X : Word} {i j x a b : ℕ} (s : Stretch W X i j x)
    (lo : i ≤ a) (ab : a ≤ b) (hi : b ≤ j) :
    Stretch W X a b (x+(a-i)) := by
  sorry

theorem stretch_of_eq {W X u v : Word} {i j : ℕ} (hj : j ≤ W.length)
    (h : X = u ++ sl W i j ++ v) : Stretch W X i j u.length := by
  sorry

theorem Track.echo {W X T : Word} {i j a b x y r n : ℕ} (t : Track X T n) (hn : n ≤ r)
    (hj : j ≤ W.length) (lo : i+D r ≤ a) (ab : a ≤ b) (hi : b+D r ≤ j)
    (sx : Stretch W X a b x) (st : Stretch W T i j y)
    (dx : a ≤ x+r ∧ x ≤ a+r) (dy : i ≤ y+2*r ∧ y ≤ i+2*r)
    (he : t.u x = t.u (x+(b-a))) :
    ∃ c, i ≤ c ∧ c+(b-a) ≤ j ∧ a < c+D r ∧ c < a+D r ∧
      sl W a b = sl W c (c+(b-a)) ∧
      ∀ d ≤ b-a, t.f (x+d) = y+(c+d-i) := by
  sorry

end EditRadius
