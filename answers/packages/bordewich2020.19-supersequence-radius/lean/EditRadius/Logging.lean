module

public import EditRadius.Index
public import EditRadius.Occurrence

@[expose] public noncomputable section

namespace EditRadius

open Finset

def witnessed {X T : Word} {n : ℕ} (t : Track X T n) (W : Word) (r : ℕ) (J : Finset Start) :
    Word → ℕ → List Slot → List ℕ → Prop
  | _, _, [], _ => True
  | L, i, s::ss, x::xs =>
    (freeAt J ss.length s →
      Carve t (L ++ sl W i x) s.value (inst W (x+s.width) ss xs) (motif W r s.address)) ∧
    witnessed t W r J (L ++ sl W i x ++ s.value) (x+s.width) ss xs
  | _, _, _, _ => False

theorem slot_witnesses {W X L : Word} {r n i : ℕ} {J : Finset Start}
    {A K : Finset ℕ} {ss : List Slot} {xs : List ℕ} {z : List Event}
    (t : Track X (write 0 W z) n) (hn : n ≤ r)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (mem : ss ∈ listsOf (slotsOf W r K A) r) (hp : placed W r J i ss xs)
    (guard : guarded W X A r L i ss xs)
    (away : Disjoint (startKeys xs \ J) (hitsAt r z)) :
    witnessed t W r J L i ss xs := by
  sorry

end EditRadius
