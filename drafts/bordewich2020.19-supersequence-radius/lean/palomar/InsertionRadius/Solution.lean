module
public import InsertionRadius.Results
public section

namespace InsertionRadiusChallenge
open InsertionRadius

theorem candidate_count (cap : Nat) (w t : Word) :
    (candidates cap w t).length ≤ cap - t.length + 1 :=
  InsertionRadius.candidate_count cap w t

theorem candidate_insertion (cap : Nat) (w t v : Word) (hv : v ∈ candidates cap w t) :
    w.Sublist v ∧ v.length = w.length + 1 :=
  InsertionRadius.candidate_insertion cap w t v hv

theorem preserve_witness (cap : Nat) (w t x : Word) (hw : w.Sublist x)
    (ht : t.Sublist x) (hl : x.length ≤ cap) (hm : ¬ t.Sublist w) :
    ∃ v ∈ candidates cap w t, v.Sublist x :=
  InsertionRadius.preserve_witness cap w t x hw ht hl hm

theorem decision (f : Family) (cap : Nat) :
    (solve f cap).isSome = true ↔ feasible f cap :=
  InsertionRadius.decision f cap

theorem returned_witness (f : Family) (cap : Nat) (x : Word) (hx : solve f cap = some x) :
    x.length ≤ cap ∧ covers f x :=
  InsertionRadius.returned_witness f cap x hx

theorem node_bound (f : Family) (cap : Nat) (h : (anchor f).length ≤ cap) :
    nodes f cap (cap - (anchor f).length) (anchor f) ≤
      treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) :=
  InsertionRadius.node_bound f cap h

theorem small_obstruction (f : Family) (cap : Nat) (hn : f ≠ [])
    (hl : (anchor f).length ≤ cap) (h : ¬ feasible f cap) :
    ∃ sub : Family, sub.Sublist f ∧ ¬ feasible sub cap ∧
      sub.length ≤ 1 + treeBound (cap - shortestLength f + 1) (cap - (anchor f).length) :=
  InsertionRadius.small_obstruction f cap hn hl h

theorem empty_feasible (cap : Nat) : feasible [] cap :=
  InsertionRadius.empty_feasible cap

end InsertionRadiusChallenge
