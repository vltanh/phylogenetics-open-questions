module

public import EditRadius.Schedule

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Track.sections {X T : Word} {n a b i j : ℕ} (t : Track X T n)
    (hab : a ≤ b) (hb : b ≤ X.length)
    (hl : (a = 0 ∧ i = 0) ∨ i = t.f a) (hr : (b = X.length ∧ j = T.length) ∨ j = t.f b) :
    i ≤ j ∧ j ≤ T.length ∧ lev (X.take a) (T.take i) + lev (sl X a b) (sl T i j) +
      lev (X.drop b) (T.drop j) ≤ n := by
  sorry

theorem Track.replacing {X T : Word} {n a b i j : ℕ} (t : Track X T n)
    (hab : a ≤ b) (hb : b ≤ X.length)
    (hl : (a = 0 ∧ i = 0) ∨ i = t.f a) (hr : (b = X.length ∧ j = T.length) ∨ j = t.f b) :
    lev (X.take a ++ sl T i j ++ X.drop b) T + lev (sl X a b) (sl T i j) ≤ n := by
  sorry

theorem slice_three {X u v w : Word} {i j : ℕ} (h : X = u++v++w)
    (hi : i = u.length) (hj : j = u.length + v.length) :
    X.take i = u ∧ sl X i j = v ∧ X.drop j = w := by
  sorry

end EditRadius
