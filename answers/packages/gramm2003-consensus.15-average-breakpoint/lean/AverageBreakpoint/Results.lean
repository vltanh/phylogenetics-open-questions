module
public import AverageBreakpoint.Defs
public section

namespace AverageBreakpoint

theorem frequencyBounds (n d : ℕ) (P : Profile) (M : Edges)
    (hv : valid n P) (ht : tour n M) (hd : cost P M ≤ d) :
    (medium P).card * P.length ≤ 8*d ∧
    (M \ (heavy P ∪ medium P)).card * P.length ≤ 2*d := by
  sorry

theorem heavyExchange (n : ℕ) (P : Profile) (M : Edges) (a b : ℕ)
    (hv : valid n P) (opt : optimal n P M)
    (hh : pair a b ∈ heavy P) (absent : pair a b ∉ M) :
    reach (geneEdges n ∪ (M ∩ (heavy P ∪ medium P))) a b := by
  sorry

theorem openedOnce (n : ℕ) (P : Profile) (M : Edges) (C : Edge)
    (hv : valid n P) (opt : optimal n P M)
    (hc : C ∈ components n (heavy P ∪ (M ∩ medium P))) :
    let fixed := heavy P ∪ (M ∩ medium P)
    ((heavy P \ M).filter (fun e => e ⊆ C)).card =
      if freeEnds fixed C = ∅ ∧ C ≠ vertices n then 1 else 0 := by
  sorry

theorem solverCorrect (n d : ℕ) (P : Profile) (hn : 0 < n) (hv : valid n P) :
    accepts n d P ↔ ∃ M, tour n M ∧ cost P M ≤ d := by
  sorry

theorem optimalScore (n d : ℕ) (P : Profile) (M : Edges)
    (hn : 0 < n) (hv : valid n P) (opt : optimal n P M) (hd : cost P M ≤ d) :
    bestScore n d P = some (score P M : ℤ) := by
  sorry

theorem witnessAtScore (n d : ℕ) (P : Profile) (hn : 0 < n) (hv : valid n P)
    (yes : accepts n d P) :
    ∃ M, optimal n P M ∧ cost P M ≤ d ∧ bestScore n d P = some (score P M : ℤ) := by
  sorry

theorem tableBound (n d : ℕ) (P : Profile) :
    tableSlots n d P ≤ 2^(10 * radius d P.length) * (2*(n+1))^3 := by
  sorry

theorem dispersionBounds (n : ℕ) (P : Profile) (M : Edges)
    (hv : valid n P) (opt : optimal n P M) :
    P.length * cost P M ≤ pairSum P ∧ pairSum P ≤ 2 * P.length * cost P M := by
  sorry

end AverageBreakpoint
