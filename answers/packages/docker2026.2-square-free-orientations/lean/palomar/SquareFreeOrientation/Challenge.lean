import SquareFreeOrientation.Defs

set_option autoImplicit false

open scoped BigOperators

namespace SquareFreeOrientation

theorem wire_certificate :
    ntST wire entry exit wireArcs.toFinset ∧ wire.girthAtLeast 6 ∧
    (wire.neighbors entry).card = 2 ∧ (wire.neighbors exit).card = 2 ∧
    (∀ v < wire.n, v ≠ entry → v ≠ exit → (wire.neighbors v).card = 3) := by
  sorry

theorem wire_cut (G : Graph) (hG : G.valid) (u v s t : ℕ) (hu : u < G.n) (hv : v < G.n)
    (hs : s < G.n) (ht : t < G.n) (A : Arcs)
    (cert : ntST (G.addWire u v) s t A) :
    ((u, G.n + entry) ∈ A ∧ (G.n + exit, v) ∈ A ∧ reachable A u v) ∨
    ((v, G.n + exit) ∈ A ∧ (G.n + entry, u) ∈ A ∧ reachable A v u) := by
  sorry

theorem fork_forces_central_input (A : Arcs) (p : ℕ)
    (candidate : forkCandidate A p) : p = 0 := by
  sorry

theorem fork_witness :
    forkCandidate forkArcs.toFinset 0 ∧
    ntExcept forkArcs.toFinset ∅ ∧
    (∀ v < fork.n, isSink forkArcs.toFinset v ↔ v = 1 ∨ v = 7) := by
  sorry

end SquareFreeOrientation
