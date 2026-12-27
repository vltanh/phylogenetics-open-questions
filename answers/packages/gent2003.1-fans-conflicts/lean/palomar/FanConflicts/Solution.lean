module
public import FanConflicts.Results
public section
open scoped Classical

namespace FanConflictsChallenge
open FanConflicts

theorem normalize (n : ℕ) (hn : 2 ≤ n) (D : Matrix n) (hD : admissible D) :
    tree (decode D) ∧ encode (decode D) = rank D ∧
      ∀ o : Observation n, agrees D o ↔ treeAgrees (decode D) o :=
  FanConflicts.normalize n hn D hD

theorem inverse (n : ℕ) (hn : 2 ≤ n) (H : Hierarchy n) (hH : tree H) :
    admissible (encode H) ∧ rank (encode H) = encode H ∧ decode (encode H) = H :=
  FanConflicts.inverse n hn H hH

theorem score_fibre (n : ℕ) (hn : 2 ≤ n) (w : Votes n) (s : ℕ) :
    Set.BijOn (encode (n := n))
      {H | tree H ∧ total (treeAgrees H) w = s}
      {D | admissible D ∧ rank D = D ∧ total (agrees D) w = s} :=
  FanConflicts.score_fibre n hn w s

end FanConflictsChallenge
