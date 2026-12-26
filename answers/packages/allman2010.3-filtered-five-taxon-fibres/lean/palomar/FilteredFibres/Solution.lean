module

public import FilteredFibres.Example

@[expose] public section

namespace FilteredFibresChallenge

open FilteredFibres

theorem pruning_table (p : Params) (hs : Symmetric p) (i : Fin 10) :
    probability p (pairPattern i) = amplitude (coords p) (patternClass i) / 32 := by
  exact FilteredFibres.pruning_table p hs i

theorem complete_ambient_fibre {p q : Params} (hp : Interior p) (hq : Interior q)
    (hs : Symmetric p) (heq : filtered p = filtered q) :
    Symmetric q ∧ q = realize (fibre (data (coords p)) (U (coords q))) ∧
      FibreDomain (data (coords p)) (U (coords q)) := by
  exact FilteredFibres.complete_ambient_fibre hp hq hs heq

theorem fibre_realizations {p : Params} (hp : Interior p) (hs : Symmetric p)
    (t : ℝ) (ht : FibreDomain (data (coords p)) t) :
    Interior (realize (fibre (data (coords p)) t)) ∧
    Symmetric (realize (fibre (data (coords p)) t)) ∧
    filtered (realize (fibre (data (coords p)) t)) = filtered p ∧
    U (coords (realize (fibre (data (coords p)) t))) = t := by
  exact FilteredFibres.fibre_realizations hp hs t ht

theorem interval_of_indistinguishable_parameters {p : Params}
    (hp : Interior p) (hs : Symmetric p) :
    ∃ l u : ℝ, l < U (coords p) ∧ U (coords p) < u ∧
      ∀ t : ℝ, l < t → t < u →
        Interior (realize (fibre (data (coords p)) t)) ∧
        Symmetric (realize (fibre (data (coords p)) t)) ∧
        filtered (realize (fibre (data (coords p)) t)) = filtered p ∧
        U (coords (realize (fibre (data (coords p)) t))) = t := by
  exact FilteredFibres.interval_of_indistinguishable_parameters hp hs

theorem interior_nonidentifiable {p : Params} (hp : Interior p) (hs : Symmetric p) :
    ∃ q : Params, Interior q ∧ Symmetric q ∧ q ≠ p ∧ filtered q = filtered p := by
  exact FilteredFibres.interior_nonidentifiable hp hs

theorem exact_rational_witness : witnessA ≠ witnessB ∧
    filtered witnessA = filtered witnessB ∧
    probability witnessA (pairPattern 2) ≠ probability witnessB (pairPattern 2) := by
  exact FilteredFibres.exact_rational_witness 

end FilteredFibresChallenge
