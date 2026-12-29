module

public import LogDetAnomalies.RouteDefs

@[expose] public section

namespace LogDetAnomalies

/-- For a fixed destination the walk ends in success, ends in failure,
or follows a parent pointer of strictly smaller rank. -/
def routed {H : Type*} (level : H → ℕ) (parent : H → Bool → H)
    (hit : (H → Bool) → H → Prop) : Prop :=
  ∀ v, (∀ t, hit t v) ∨ (∀ t, ¬hit t v) ∨
    ((∀ d, level (parent v d) < level v) ∧
      ∀ t, hit t v ↔ hit t (parent v (t v)))

def routeTable {E H : Type*} [DecidableEq E] (A : (H → Bool) → List E)
    (C : (H → Bool) → Finset E) : Prop :=
  ∀ e, ∃ (level : H → ℕ) (parent : H → Bool → H)
    (hit : (H → Bool) → H → Prop) (x z : H), routed level parent hit ∧
    (∀ t, e ∈ A t ↔ hit t x) ∧ (∀ t, e ∈ C t ↔ hit t z)

end LogDetAnomalies
