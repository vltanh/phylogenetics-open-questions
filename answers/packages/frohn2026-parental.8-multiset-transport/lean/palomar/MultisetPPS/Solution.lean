module

public import MultisetPPS.Main

set_option autoImplicit false

public section

namespace MultisetPPSChallenge

open MultisetPPS

theorem path_nodup (N : Network) (hN : RootedDAG N) (p : Path)
    (hp : follows N N.root p) : (N.root :: p).Nodup := by
  exact MultisetPPS.path_nodup N hN p hp

theorem witness_bound (N : Network) (hN : RootedDAG N) (witnesses : Finset Path) (v : ℕ)
    (hw : ∀ p ∈ witnesses, follows N N.root p) :
    (witnesses.biUnion (prefixesAt N v)).card ≤ witnesses.card := by
  exact MultisetPPS.witness_bound N hN witnesses v hw

theorem row_capacity_iff {σ : Type} [Fintype σ] (requests : σ → ℕ) (supply : ℕ) :
    Nonempty ((Σ b : σ, Fin (requests b)) ↪ Fin supply) ↔ (∑ b, requests b) ≤ supply := by
  exact MultisetPPS.row_capacity_iff requests supply

theorem transport_row (P : Problem) (F : Transport) (hF : Legal P F)
    (e : ℕ × ℕ) (he : e ∈ P.network.arcs) (a : ℕ) (ha : a ∈ P.states) :
    Nonempty ((Σ b : P.states, Fin (F.flows e a b.val)) ↪ Fin (F.multiplicity e.1 a)) := by
  exact MultisetPPS.transport_row P F hF e he a ha

end MultisetPPSChallenge
