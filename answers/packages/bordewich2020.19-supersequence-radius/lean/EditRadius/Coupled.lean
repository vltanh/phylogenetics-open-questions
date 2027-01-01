module

public import EditRadius.Gaps
public import EditRadius.Span

@[expose] public noncomputable section

namespace EditRadius

open Finset

def coupled (W : Word) (r : ℕ) (z : List Event) (v : List Duo) :=
  (∀ d ∈ v, Visible W r z d ∧ sameMark W r d) ∧ v.Pairwise (follows W r)

theorem pair_up {W : Word} {A : Finset ℕ} {r : ℕ} {s t z : List Event}
    (hs : legal W.length A 0 s) (ht : legal W.length A 0 t) (sz : s.length ≤ r)
    (profile_eq : profile (partitionGrid W r) r W none s = profile (partitionGrid W r) r W none t)
    (keys : traceKeys (partitionGrid W r) 0 s ∩ query (partitionGrid W r) r z ⊆
      traceKeys (partitionGrid W r) 0 t) :
    ∃ v : List Duo, v.map Prod.fst = s ∧ v.map Prod.snd = t ∧ coupled W r z v := by
  sorry

end EditRadius
