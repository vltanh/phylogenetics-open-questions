module

public import CoopSplitRefinement.Defs
import all Mathlib.Data.List.Sort

set_option autoImplicit false

@[expose] public section

namespace CoopSplitRefinement
open Finset
open scoped BigOperators NNReal
noncomputable section

variable {m : ℕ} {G H : Graph m} {w : Fin m → ℝ≥0}
  {a b c : ℝ≥0} {x y z : ℕ} {s : Fin m} {tags : Finset (Fin m)}

open A2

lemma A2.Stage.trace.valid {S T : Stage m} {k : ℕ} {d : Fin k → ℕ × ℕ}
    (h : S.trace T d) : S.call T := by
  obtain ⟨a,b,c,e,f,g,⟨card,forbidden,disj⟩,r⟩ := h
  refine ⟨a,b,c,e,f,⟨g,?_⟩,r⟩
  intro X hx
  have each (i : Fin k) : ∃ z ∈ X, Stage.intervenes (d i).1 (d i).2 z := by
    obtain ⟨h1,h2,h3⟩ := forbidden i
    exact hx.2.2 _ (mem_range.mpr h1) _ (mem_range.mpr h2) h3
  choose p hp hit using each
  have le : (univ : Finset (Fin k)).card ≤ X.card := by
    refine card_le_card_of_injOn p (fun i _ => hp i) ?_
    intro i _ j _ eq
    by_contra ne
    exact disj i j ne _ (hx.2.1 (hp i)) (hit i) (by rw [eq]; exact hit j)
  simpa only [card, card_univ, Fintype.card_fin] using le

set_option maxHeartbeats 2000000 in
/-- `lem:run` The restricted compatible system gives the path inside the polygon. -/
theorem Proof.witness_call :
    Witness.input.call Witness.tree ∧
    Witness.input.polygon ++ Witness.path = witness ∧
    (∀ a ∈ Witness.tree.chords, ∀ b ∈ Witness.tree.chords, ¬crosses a b) ∧
    (∀ t : Fin 6, ∃ a ∈ Witness.input.chords,
      a.labels = {t} ∧ (a.lo,a.hi) = gapPairs t) ∧
    (∀ i : Fin 12, (Witness.input.endpoint i.val).labels = {endpointWord i}) := by
  refine ⟨Stage.trace.valid (d := ![(0,4),(4,9),(10,11)]) ?_, ?_⟩
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2000000 in
/-- `lem:cascade` The nested partitions and recursive labels follow the greedy minimum rule. -/
theorem Proof.cascade :
    Cut.outer.call Cut.inner ∧ Cut.inner.call Cut.base ∧
    Cut.outer.polygon = Cut.outside ∧ Cut.inner.polygon = Cut.inside ∧
    Cut.base.names = [14,15] ∧ Cut.base.chords = [⟨0,1,{2,4}⟩] ∧
    Cut.chord = [⟨14,15,{2,4}⟩] := by
  refine ⟨Stage.trace.valid (d := ![(2,3),(5,6),(6,8),(9,10),(11,13),(15,0)]) ?_,
    Stage.trace.valid (d := ![(1,5),(5,1)]) ?_, ?_, ?_, rfl, rfl, rfl⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end

end CoopSplitRefinement
