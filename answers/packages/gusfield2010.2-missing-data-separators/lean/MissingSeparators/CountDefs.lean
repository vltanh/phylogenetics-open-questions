module

public import MissingSeparators.CoverDefs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Combinatorics.SimpleGraph.Star

@[expose] public section

namespace MissingSeparators

open Finset
open scoped Classical

abbrev Choices (n : ℕ) := Fin n → Bool

noncomputable def crossingPairs (n : ℕ) :=
  (univ : Finset (Choices n × Choices n)).filter (fun p => Cross piAdj (cut p.1) (cut p.2))

noncomputable def completeBound (n : ℕ) :=
  2^2 * Fintype.card (Row n) * (Fintype.card (Column n))^2

end MissingSeparators
