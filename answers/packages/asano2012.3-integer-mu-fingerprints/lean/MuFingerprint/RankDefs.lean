module

public import MuFingerprint.Defs

@[expose] public section

namespace MuFingerprint

/-- A refinement step interns each pair of the preceding rank and the new symbol. -/
def Ranked {V I A : Type*} (key : V → I → A) (step : (V → ℕ) → (V → A) → V → ℕ) : Prop :=
  ∀ (r : V → ℕ) i u v, step r (fun x => key x i) u = step r (fun x => key x i) v ↔
    r u = r v ∧ key u i = key v i

def streamRank {V I A : Type*} (key : V → I → A) (step : (V → ℕ) → (V → A) → V → ℕ)
    (order : List I) (seed : V → ℕ) : V → ℕ :=
  order.foldl (fun r i => step r (fun x => key x i)) seed

end MuFingerprint
