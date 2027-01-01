module

public import EditRadius.FullSplit

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 27** (`lem:clean`). The optimal placement gives an exact comparison if the missing starts are unmentioned. -/
theorem node_clean {I : Type} {W X : Word} {A K : Finset ℕ} {T : I → Word}
    {r : ℕ} {z : I → List Event} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (mem : ss ∈ listsOf (slotsOf W r K A) r) (p : placed W r J 0 ss xs)
    (h : X = inst W 0 ss xs) (guard : guarded W X A r [] 0 ss xs)
    (i : I) (dist : lev (T i) X ≤ r) (hz : optimumScript W (T i) A (z i))
    (sz : (z i).length ≤ 2*r)
    (away : Disjoint (startKeys xs \ J) ((nodeFor W r z ss J).hits i)) :
    cleanRow (nodeFor W r z ss J) X (T i) r := by
  obtain ⟨hlegal,word,_⟩ := hz
  have path : Path (lev (T i) X) X (write 0 W (z i)) := by
    rw [word]
    exact reverse_budget ((lev_iff ..).mp le_rfl)
  obtain ⟨t⟩ := path_track path
  have pieces := slot_witnesses t dist hlegal sz mem p guard away
  have full := split_complete t z p h pieces
  rw [word] at full
  exact ⟨dist,full⟩

end EditRadius
