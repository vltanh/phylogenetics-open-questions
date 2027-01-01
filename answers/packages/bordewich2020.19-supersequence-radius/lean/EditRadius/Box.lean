module

public import EditRadius.Saving
public import EditRadius.Boundary
public import EditRadius.PeriodSpan

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Box (W : Word) (r a b p i j : ℕ) : Prop where
  per : p ∈ shortPeriods W r a b
  least : p = sInf (shortPeriods W r a b)
  bound : b ≤ W.length
  lo : a+D r ≤ i
  wide : i+H r ≤ j-H r
  hi : j+D r ≤ b
  zl : (i-a)%p = 0
  zr : (j-a)%p = 0

abbrev zone (W : Word) (A : Finset ℕ) (r i j : ℕ) (l m u : List Event) :=
  Fences W A l m u i (i+H r) (j-H r) j

def clearBox (r i j : ℕ) (z : List Event) :=
  ∀ e ∈ z, e.pos < i-D r ∨ j+D r ≤ e.pos

theorem box_size {W : Word} {r a b p i j : ℕ} (g : Box W r a b p i j) :
    i ≤ j ∧ j ≤ W.length ∧ a+p ≤ W.length ∧ H r ≤ j := by
  sorry

theorem zone_cuts {W : Word} {A : Finset ℕ} {r a b p i j n : ℕ} {l m u z : List Event}
    (g : Box W r a b p i j) (s : zone W A r i j l m u)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r) (away : clearBox r i j z)
    (size : (l++m++u).length ≤ r) (hn : n ≤ r)
    (t : Track (write 0 W (l++m++u)) (write 0 W z) n) :
    ∃ h k v, i ≤ h ∧ h ≤ i+H r ∧ j-H r ≤ k ∧ k ≤ j ∧
      (h-a)%p = 0 ∧ (k-a)%p = 0 ∧
      sl (write 0 W z) (t.f (spot W i l h)) (t.f (spot W (j-H r) (l++m) k)) =
        copies (sl W a (a+p)) v := by
  sorry

end EditRadius
