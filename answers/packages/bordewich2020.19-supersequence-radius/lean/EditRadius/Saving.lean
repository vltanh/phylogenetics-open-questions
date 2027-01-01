module

public import EditRadius.Bisect
public import EditRadius.Clear

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Fences.displacements {W : Word} {A : Finset ℕ} {l m u : List Event}
    {i a b j r : ℕ} (f : Fences W A l m u i a b j) (size : (l++m++u).length ≤ r) :
    (i ≤ spot W i l i+r ∧ spot W i l i ≤ i+r) ∧
    (b ≤ spot W b (l++m) b+r ∧ spot W b (l++m) b ≤ b+r) := by
  sorry

theorem Fences.replace {W T : Word} {A : Finset ℕ} {l m u : List Event}
    {i a b j h k p q n : ℕ} (f : Fences W A l m u i a b j)
    (t : Track (write 0 W (l++m++u)) T n)
    (h1 : i ≤ h) (h2 : h ≤ a) (k1 : b ≤ k) (k2 : k ≤ j)
    (hl : (spot W i l h = 0 ∧ p = 0) ∨ p = t.f (spot W i l h))
    (hr : (spot W b (l++m) k = (write 0 W (l++m++u)).length ∧ q = T.length) ∨
      q = t.f (spot W b (l++m) k)) :
    lev (part W 0 h l ++ sl T p q ++ part W k W.length u) T +
      lev (part W h k m) (sl T p q) ≤ n := by
  sorry

theorem Stretch.slice {W X : Word} {i j x a b : ℕ} (s : Stretch W X i j x)
    (lo : i ≤ a) (ab : a ≤ b) (hi : b ≤ j) :
    sl X (x+(a-i)) (x+(b-i)) = sl W a b := by
  sorry

end EditRadius
