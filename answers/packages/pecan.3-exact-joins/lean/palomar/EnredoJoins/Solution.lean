import EnredoJoins.Defs

set_option autoImplicit false

open scoped BigOperators

namespace EnredoJoinsChallenge

open EnredoJoins

theorem unique_compatible_partner {m : Nat} (S : Snapshot m) {e f g : Endpoint m}
    (h₁ : Compatible S e f) (h₂ : Compatible S e g) : f = g := by
  sorry

theorem feasible_iff_joinable (C : Component) {i j : Nat} (h : i < j) :
    feasible C (j - i) i j = true ↔ Joinable C i j := by
  sorry

theorem path_cycle_minimum (C : Component) :
    achievable C (algorithm C) ∧ ∀ k, achievable C k → algorithm C ≤ k := by
  sorry

theorem distinct_ports_compress (C : Component)
    (h : (List.ofFn fun e : Fin C.size => [C.left e.val, C.right e.val]).flatten.Nodup) :
    achievable C 1 := by
  sorry

theorem greedy_obstruction (C : Component)
    (left : C.left = (fun i => (threeEdges i).1))
    (right : C.right = (fun i => (threeEdges i).2))
    (path : C.circular = false) (size : C.size = 3) :
    algorithm C = 1 ∧ C.legal 0 1 2 = true ∧ C.legal 0 2 3 = false ∧
      C.legal 1 2 3 = true ∧ C.legal 0 1 3 = true := by
  sorry

theorem templates_are_maximal {n : Nat} (words : Fin n → Word) (templates : Finset Word)
    (h : Explains words templates) (t : Word) :
    t ∈ templates ↔ MaximalObserved words t := by
  sorry

theorem all_assignments {n : Nat} (words : Fin n → Word) (templates : Finset Word)
    (h : Explains words templates) (assign : Fin n → Word) :
    Assignment words templates assign ↔ ∀ i, Candidate words i (assign i) := by
  sorry

theorem forced_mergers {n : Nat} (words : Fin n → Word) (templates : Finset Word)
    (h : Explains words templates) {i j : Fin n} (distinct : i ≠ j) :
    (∀ assign : Fin n → Word, Assignment words templates assign → assign i = assign j) ↔
      ∃ t : Word, (∀ u, Candidate words i u ↔ u = t) ∧
        (∀ u, Candidate words j u ↔ u = t) := by
  sorry

end EnredoJoinsChallenge
