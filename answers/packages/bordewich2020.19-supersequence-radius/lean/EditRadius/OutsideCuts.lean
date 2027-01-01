module

public import EditRadius.Outside

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Outside.left_cut {W T : Word} {A : Finset ℕ} {l m u : List Event} {r a b y n : ℕ}
    (o : Outside W T A l m u r a b y) (t : Track (write 0 W (l++m++u)) T n)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r) :
    let i := edge W r (a-G r)
    ∃ h, i ≤ h ∧ h ≤ edge W r a ∧
      ((spot W i l h = 0 ∧ y+(h-i) = 0) ∨ y+(h-i) = t.f (spot W i l h)) := by
  sorry

theorem Outside.right_cut {W T : Word} {A : Finset ℕ} {l m u : List Event} {r a b y n : ℕ}
    (o : Outside W T A l m u r a b y) (t : Track (write 0 W (l++m++u)) T n)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r) :
    let i := edge W r (a-G r)
    let d := edge W r (b+1)
    ∃ k, d ≤ k ∧ k ≤ edge W r (b+1+G r) ∧
      ((spot W d (l++m) k = (write 0 W (l++m++u)).length ∧ y+(k-i) = T.length) ∨
        y+(k-i) = t.f (spot W d (l++m) k)) := by
  sorry

end EditRadius
