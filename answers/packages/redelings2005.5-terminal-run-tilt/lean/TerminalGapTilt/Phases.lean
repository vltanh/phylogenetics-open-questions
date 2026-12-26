module

public import TerminalGapTilt.Core

@[expose] public section

namespace TerminalGapTilt

private theorem assignPhases_erases (p : Phase) (w : Word) :
    (assignPhases p w).map Prod.fst = w := by
  induction w generalizing p with
  | nil => rfl
  | cons x rest h => simp [assignPhases, h]

private def canComplete (p : Phase) (w : Word) : Prop :=
  (p = .middle → Move.matchBoth ∈ w) ∧
  (p = .trailing → Move.matchBoth ∉ w)

private theorem accepting_iff (p : Phase) (path : List (Move × Phase)) :
    AcceptingSuffix p path ↔
      canComplete p (path.map Prod.fst) ∧ path = assignPhases p (path.map Prod.fst) := by
  induction path generalizing p with
  | nil => cases p <;> simp [AcceptingSuffix, canComplete, assignPhases]
  | cons node rest h =>
    obtain ⟨x, q⟩ := node
    by_cases hm : Move.matchBoth ∈ rest.map Prod.fst <;>
    cases p <;> cases q <;> cases x <;>
      simp [AcceptingSuffix, h, canComplete, hm, assignPhases, canFollow, canStart]

/-- A visible word has one accepting phase assignment from the initial phase. -/
theorem unique_accepting_phases (w : Word) :
    ∃! path : List (Move × Phase),
      path.map Prod.fst = w ∧ AcceptingSuffix .leading path := by
  refine ⟨assignPhases .leading w, ⟨assignPhases_erases _ _, ?_⟩, ?_⟩
  · apply (accepting_iff _ _).2
    rw [assignPhases_erases]
    simp [canComplete]
  · intro path hp
    exact ((accepting_iff _ _).1 hp.2).2.trans (congrArg (assignPhases .leading) hp.1)

end TerminalGapTilt
