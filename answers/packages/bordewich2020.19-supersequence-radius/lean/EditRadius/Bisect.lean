module

public import EditRadius.Bookends
public import EditRadius.Sections

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Fences.bisect {W : Word} {A : Finset ℕ} {l m u : List Event} {i a b j h k : ℕ}
    (f : Fences W A l m u i a b j) (h1 : i ≤ h) (h2 : h ≤ a) (k1 : b ≤ k) (k2 : k ≤ j) :
    let X := write 0 W (l++m++u)
    let x := spot W i l h
    let y := spot W b (l++m) k
    x ≤ y ∧ y ≤ X.length ∧ X.take x = part W 0 h l ∧
      sl X x y = part W h k m ∧ X.drop y = part W k W.length u := by
  sorry

theorem shortest_middle {W : Word} {A : Finset ℕ} {l m u : List Event} {h k : ℕ}
    (hh : h ≤ k) (hk : k ≤ W.length)
    (hl : legal h A 0 l) (hm : legal k A h m) (hu : legal W.length A k u)
    (opt : (l++m++u).length = lev W (write 0 W (l++m++u))) :
    lev (part W h k m) (sl W h k) = m.length := by
  sorry

end EditRadius
