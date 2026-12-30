module

public import LogDetAnomalies.RouteDefs

@[expose] public section

namespace LogDetAnomalies

/-- An arc is stored as its lower endpoint and its parent. -/
def traces {H : Type*} (r : H → ℕ) (up : H → Bool → H)
    (use : (H → Bool) → H → H × H → Prop) : Prop :=
  ∀ v, (r v = 0 ∧ ∀ t e, ¬use t v e) ∨
    ((∀ d, r (up v d) < r v) ∧
     ∀ t e, use t v e ↔ e = (v,up v (t v)) ∨ use t (up v (t v)) e)

def advance {H : Type*} [DecidableEq H] (up : H → Bool → H)
    (v : H) (d : Bool) (x : H) : H := if x = v then up v d else x

def attainable {H : Type*} (α : H → ℝ)
    (use : (H → Bool) → H → H × H → Prop) (a b c : H) : Prop :=
  ∃ x : Draw H, allowed α x ∧ ∃ e, use (firstSwitch x) a e ∧
    use (secondSwitch x) c e ∧ ¬use (secondSwitch x) b e

end LogDetAnomalies
