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
  have bw := f.bj.trans f.jw
  have lm := legal_join (Nat.zero_le _) f.ab (f.widen f.ia le_rfl le_rfl f.bj).1 f.hm
  have left := spot_band le_rfl (f.ia.trans (f.ab.trans bw)) f.hl
  have right := spot_band le_rfl bw lm
  simp only [List.length_append] at right size
  omega

theorem Fences.replace {W T : Word} {A : Finset ℕ} {l m u : List Event}
    {i a b j h k p q n : ℕ} (f : Fences W A l m u i a b j)
    (t : Track (write 0 W (l++m++u)) T n)
    (h1 : i ≤ h) (h2 : h ≤ a) (k1 : b ≤ k) (k2 : k ≤ j)
    (hl : (spot W i l h = 0 ∧ p = 0) ∨ p = t.f (spot W i l h))
    (hr : (spot W b (l++m) k = (write 0 W (l++m++u)).length ∧ q = T.length) ∨
      q = t.f (spot W b (l++m) k)) :
    lev (part W 0 h l ++ sl T p q ++ part W k W.length u) T +
      lev (part W h k m) (sl T p q) ≤ n := by
  obtain ⟨order, bound, pref, mid, suff⟩ := f.bisect h1 h2 k1 k2
  have saved := t.replacing order bound hl hr
  rw [pref, mid, suff] at saved
  exact saved

theorem Stretch.slice {W X : Word} {i j x a b : ℕ} (s : Stretch W X i j x)
    (lo : i ≤ a) (ab : a ≤ b) (hi : b ≤ j) :
    sl X (x+(a-i)) (x+(b-i)) = sl W a b := by
  rw [show x+(b-i) = x+(a-i)+(b-a) by omega]
  exact (s.inner lo ab hi).eq

end EditRadius
