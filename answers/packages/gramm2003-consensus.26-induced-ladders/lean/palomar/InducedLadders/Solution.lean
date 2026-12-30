module

public import InducedLadders.Results

/-! Draft wrappers for the four Challenge targets. -/
public section

namespace InducedLaddersChallenge

open InducedLadders

/-- The hardness construction gives a valid contact map and every vertex has a bridge. -/
theorem bridge_host_valid (G : ContactMap) (parallel : Bool) (hG : Valid G) :
    Valid (bridgeHost G parallel) ∧ NoIsolates (bridgeHost G parallel) := by
  exact InducedLadders.bridge_host_valid G parallel hG

/-- Theorem 1. The pendant-bridge reduction is exact for both orientations. -/
theorem independent_iff_ladder (G : ContactMap) (parallel : Bool) (r : ℕ) (hG : Valid G) :
    HasIndependentSet G r ↔ EmbedsFrom (ladder parallel r) (bridgeHost G parallel) 0 := by
  exact InducedLadders.independent_iff_ladder G parallel r hG

/-- Lemma 3. For a matching host, an induced ladder occurrence is exactly an oriented
endpoint subsequence across one cut. -/
theorem ladder_cut_exact (H : ContactMap) (parallel : Bool) (r start finish : ℕ)
    (hH : Valid H) (hm : Matching H) (hr : 0 < r) :
    EmbedsBetween (ladder parallel r) H start finish ↔
      LadderContacts H parallel r start finish := by
  exact InducedLadders.ladder_cut_exact H parallel r start finish hH hm hr

/-- Theorem 4. At the least possible finish of the next block, the suffix gives an exact
feasibility test for all remaining blocks. -/
theorem earliest_finish_exact (H : ContactMap) (parallel : Bool) (r start finish : ℕ)
    (rest : List (Bool × ℕ)) (hH : Valid H) (hm : Matching H) (hr : 0 < r)
    (hrest : ∀ b ∈ rest, 0 < b.2)
    (hex : EmbedsBetween (ladder parallel r) H start finish)
    (hmin : ∀ earlier < finish, ¬ EmbedsBetween (ladder parallel r) H start earlier) :
    EmbedsFrom (ladderPattern ((parallel, r) :: rest)) H start ↔
      EmbedsFrom (ladderPattern rest) H (finish + 1) := by
  exact InducedLadders.earliest_finish_exact H parallel r start finish rest hH hm hr hrest hex hmin

end InducedLaddersChallenge
