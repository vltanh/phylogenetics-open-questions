import TrailIntervals.Model

noncomputable section
open scoped Classical

open TrailIntervals

namespace TrailIntervalsChallenge

theorem exact_refinement_interval {n : ℕ} (hn : 4 ≤ n) (T : Phylogeny n)
    (hT : T.valid) (c : Character n) (k : ℕ) :
    (∃ R : Phylogeny n, R.binary ∧ R.refines T ∧ hardScore R c = k) ↔
      vertexCut T c ≤ k ∧ k ≤ hardScore T c := by
  sorry

theorem parsimony_one_spr {n : ℕ} {U V : Phylogeny n} (move : oneSPR U V)
    (c : Character n) :
    hardScore U c ≤ hardScore V c + 1 ∧ hardScore V c ≤ hardScore U c + 1 := by
  sorry

theorem bound_consistent {n : ℕ} (P : Finset (Character n)) (T U V : Phylogeny n)
    (move : oneSPR U V) :
    searchBound P U T ≤ searchBound P V T + 1 ∧
      searchBound P V T ≤ searchBound P U T + 1 := by
  sorry

theorem bound_admissible {n : ℕ} (hn : 4 ≤ n) (P : Finset (Character n))
    (T U R : Phylogeny n) (hT : T.valid) (hR : R.binary) (goal : R.refines T)
    (k : ℕ) (path : Steps k U R) :
    searchBound P U T ≤ k := by
  sorry

theorem zero_exactly_at_goal {n : ℕ} (hn : 4 ≤ n) (S T U : Phylogeny n)
    (hT : T.valid) (hU : U.binary) :
    searchBound (trailPool S T) U T = 0 ↔ U.refines T := by
  sorry

theorem one_trail_gap (m : ℕ) (hm : 2 ≤ m) :
    ∃ S T : Phylogeny (2 * m + 3), S.binary ∧ T.binary ∧
      (∀ c, nontrivial c → S.displays c → ∃ d, T.displays d ∧ incompatible c d) ∧
      (∃ u v, u ≠ v ∧ ∀ w, backboneEndpoint S w ↔ w = u ∨ w = v) ∧
      m - 1 ≤ searchBound (trailPool S T) S T := by
  sorry

end TrailIntervalsChallenge
