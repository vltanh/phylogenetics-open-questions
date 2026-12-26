module

public import RootBlob.CoalescentDefs

@[expose] public section

namespace RootBlob.Coalescent

/-- All ordered pairs of distinct lineage positions. Both child orientations
occur once, so the induced genealogy law does not depend on forest order.
Unit rates here are twice the conventional Kingman pair rate. -/
def orderedPairs {α : Type} (xs : List α) : List (α × α × List α) :=
  (picks xs).flatMap (fun p => (picks p.2).map (fun q => (p.1, q.1, q.2)))

def choiceSum {α : Type} (score : α → List α → Int) (xs : List α) : Int :=
  ((picks xs).map (fun q => score q.1 q.2)).sum

/-- The symmetrized generator assigns rate one to each ordered pair. Equivalently,
each unordered pair has rate two and a fair choice of child orientation. -/
def orderedGenerator {α : Type} (test : List (Tree α) → Int)
    (forest : List (Tree α)) : Int :=
  ((orderedPairs forest).map (fun q => test (mergePair q) - test forest)).sum

/-- An unnormalized uniformization tick with `C` clock slots. When the number
of active ordered clocks is at most `C`, the remaining slots are self-loops. -/
def clockOperator {α : Type} (C : Nat) (test : List (Tree α) → Int)
    (forest : List (Tree α)) : Int :=
  (C : Int) * test forest + orderedGenerator test forest

/-- The exact unnormalized test expectation after a specified number of clock ticks. -/
def clockIterate {α : Type} (C : Nat) : Nat → (List (Tree α) → Int) →
    List (Tree α) → Int
  | 0, test => test
  | k + 1, test => clockOperator C (clockIterate C k test)

/-- A concrete finite list of equally weighted successor states. Every actual
ordered merger occupies one slot, and unused slots repeat the current state. -/
def clockStep {α : Type} (N : Nat) (forest : List (Tree α)) : List (List (Tree α)) :=
  (orderedPairs forest).map mergePair ++
    List.replicate (N * (N - 1) - (orderedPairs forest).length) forest

/-- Final forests from every equally weighted length-`k` clock history.
Multiplicity records how many clock histories give the same final forest. -/
def clockOutcomes {α : Type} (N : Nat) : Nat → List (Tree α) → List (List (Tree α))
  | 0, forest => [forest]
  | k + 1, forest => (clockStep N forest).flatMap (clockOutcomes N k)

end RootBlob.Coalescent
