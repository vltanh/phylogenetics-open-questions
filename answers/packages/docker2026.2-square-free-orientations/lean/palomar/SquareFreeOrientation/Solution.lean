import SquareFreeOrientation.Defs

set_option autoImplicit false

open scoped BigOperators

namespace SquareFreeOrientationChallenge

open SquareFreeOrientation

/-- Explicit two-port graph and acyclic non-transitive orientation. -/
theorem wire_certificate :
    ntST wire entry exit wireArcs.toFinset ∧ wire.girthAtLeast 6 ∧
    (wire.neighbors entry).card = 2 ∧ (wire.neighbors exit).card = 2 ∧
    (∀ v < wire.n, v ≠ entry → v ≠ exit → (wire.neighbors v).card = 3) := by
  sorry

/-- In any orientation of a graph with a substituted wire, the two attachments
    have compatible directions and there is a directed passage. -/
theorem wire_cut (G : Graph) (u v s t : ℕ) (hu : u < G.n) (hv : v < G.n)
    (hne : u ≠ v) (hs : s < G.n) (ht : t < G.n) (A : Arcs)
    (cert : ntST (G.addWire u v) s t A) :
    ((u, G.n + entry) ∈ A ∧ (G.n + exit, v) ∈ A ∧ reachable A u v) ∨
    ((v, G.n + exit) ∈ A ∧ (G.n + entry, u) ∈ A ∧ reachable A v u) := by
  sorry

/-- The finite fork check, after exempting the three replaced edges. -/
theorem fork_forces_central_input (A : Arcs) (p : ℕ)
    (candidate : forkCandidate A p) : p = 0 := by
  sorry

/-- All the core arcs of the successful orientation are safe. -/
theorem fork_witness :
    forkCandidate forkArcs.toFinset 0 ∧
    ntExcept forkArcs.toFinset ∅ ∧
    (∀ v < fork.n, isSink forkArcs.toFinset v ↔ v = 1 ∨ v = 7) := by
  sorry

/-- The concrete reduction produces cubic graphs with no cycle of length below six. -/
theorem reduction_cubic_girth (n : ℕ) (clauses : List Clause)
    (valid : ValidFormula n clauses) :
    (reduce n clauses).cubic ∧ (reduce n clauses).girthAtLeast 6 := by
  sorry

/-- Correctness in both directions for the designated source and sink. -/
theorem reduction_correct (n : ℕ) (clauses : List Clause)
    (valid : ValidFormula n clauses) :
    (∃ value, NaeSat clauses value) ↔
    (∃ A, ntST (reduce n clauses) 0 1 A) := by
  sorry

end SquareFreeOrientationChallenge
