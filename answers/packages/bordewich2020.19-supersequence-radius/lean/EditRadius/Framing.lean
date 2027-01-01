module

public import EditRadius.RoundBox

@[expose] public noncomputable section

namespace EditRadius

open Finset

def beforeBlock (r s : ℕ) (l : List Event) := ∀ e ∈ l, e.pos+3*H r < s
def afterBlock (r t : ℕ) (u : List Event) := ∀ e ∈ u, t+3*H r < e.pos

theorem frame {W : Word} {A : Finset ℕ} {r a b p s t : ℕ} {l m u : List Event}
    (hp : p ∈ shortPeriods W r a b) (hm : p = sInf (shortPeriods W r a b)) (hw : b ≤ W.length)
    (lo : a+3*H r < s) (st : s ≤ t) (hi : t+3*H r < b)
    (hl : legal W.length A 0 l) (hmid : legal W.length A 0 m) (hu : legal W.length A 0 u)
    (left : beforeBlock r s l) (middle : ∀ e ∈ m, s ≤ e.pos ∧ e.pos ≤ t) (right : afterBlock r t u) :
    zone W A r (boxLeft r a p s) (boxRight r a p t) l m u := by
  sorry

theorem frame_legal {W : Word} {A : Finset ℕ} {r i j : ℕ} {l m u : List Event}
    (f : zone W A r i j l m u) : legal W.length A 0 (l++m++u) := by
  sorry

end EditRadius
