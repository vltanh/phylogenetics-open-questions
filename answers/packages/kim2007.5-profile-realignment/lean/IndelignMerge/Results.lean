import IndelignMerge.Model

open IndelignMerge
open scoped BigOperators

namespace IndelignMergeChallenge

theorem preserves_profile_column_order {r : ℕ} (lengths : Coord r)
    (path : List (Step r)) (legal : legalMerge lengths path) (i : Fin r) :
    ((decode emptyCoord path).flatMap fun col =>
      ((col.filter fun a : ColumnToken r => a.1 = i).toList.mergeSort fun a b => decide (a.2 ≤ b.2)).map Prod.snd) =
      List.range (lengths i) := by
  sorry

theorem preserves_pinned_pair {r : ℕ} (pins : List (Finset (ColumnToken r)))
    (cols : List (Finset (ColumnToken r))) (safe : respectsPins pins cols)
    (pin : Finset (ColumnToken r)) (inPins : pin ∈ pins)
    (t u : ColumnToken r) (ht : t ∈ pin) (hu : u ∈ pin)
    (col : Finset (ColumnToken r)) (hc : col ∈ cols) (seen : t ∈ col) :
    u ∈ col := by
  sorry

theorem each_move_consumes_columns {r : ℕ} (x : Coord r) (d : Step r) (hd : d.Nonempty) :
    (∑ i : Fin r, advance x d i) = (∑ i : Fin r, x i) + d.card := by
  sorry

theorem same_block_same_action {t : ℕ} (leaves old new : Occupancy t)
    (rule : preservesBlock leaves old new) (equalLeaves : old ∩ leaves = new ∩ leaves)
    (p c : Fin t) : ((p ∈ old) ↔ (p ∈ new)) ∧ ((c ∈ old) ↔ (c ∈ new)) := by
  sorry

theorem geometric_event_exact (q : ℚ) (k : ℕ) (hk : 1 ≤ k) :
    lengthWeight (.geometric q) k =
      openWeight (.geometric q) * ((extendWeight (.geometric q) 1).2)^(k-1) *
        finishWeight (.geometric q) 1 := by
  sorry

theorem widget_match_exit (e : EdgeRates) (r : Rules) (cut : Bool) :
    edgeNext e r cut .matched .ready = [(.ready, (1-e.pI)*(1-e.pD))] ∧
    edgeNext e r cut .matched .afterInsert = [(.ready, (1-e.pD))] := by
  sorry

theorem silence_length_cost (e : EdgeRates) (k : ℕ) :
    edgeNext e ⟨false, false⟩ false .silence (.insertion k true) =
      [(.insertion k false, 1)] ∧
    edgeNext e ⟨true, false⟩ false .silence (.insertion k true) = [] := by
  sorry

theorem terminal_insertion (e : EdgeRates) (r : Rules) (k : ℕ) :
    edgeTerminal e r (.insertion k true) = finishWeight e.insertions k ∧
    edgeTerminal e r .ready = 1 - e.pI := by
  sorry

theorem dynamic_score_exact {State : Type} (arcs : State → List (State × ℚ))
    (finish : State → ℚ) (nonnegative : ∀ s a, a ∈ arcs s → 0 ≤ a.2)
    (n : ℕ) (s : State) :
    dynamicScore arcs finish n s = best (acceptingWeights arcs finish n s) := by
  sorry

theorem candidate_dominates_incumbent {State : Type} (arcs : State → List (State × ℚ))
    (finish : State → ℚ) (nonnegative : ∀ s a, a ∈ arcs s → 0 ≤ a.2)
    (n : ℕ) (s : State) (incumbent : ℚ)
    (feasible : incumbent ∈ acceptingWeights arcs finish n s) :
    incumbent ≤ dynamicScore arcs finish n s := by
  sorry

theorem anchored_shift_ratio (m : ℕ) :
    flankAlternative m / flankIncumbent m = ((112 : ℚ) / 81)^m / 16 := by
  sorry

theorem shift_strict_improvement (m : ℕ) (longEnough : 9 ≤ m) :
    flankIncumbent m < flankAlternative m := by
  sorry

end IndelignMergeChallenge
