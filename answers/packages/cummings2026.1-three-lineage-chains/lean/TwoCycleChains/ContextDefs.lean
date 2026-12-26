module

public import TwoCycleChains.BlockDefs

@[expose] public noncomputable section
namespace TwoCycleChains

/-- Project the signature to the coordinates observable on a fixed stem.
Here m counts descendants and k counts outside taxa. -/
def visible {k : ℕ} (m : ℕ) (q : Fin k → ℝ) (s t : Summary) : Prop :=
  (2 ≤ m → 2 ≤ k → s 0 = t 0) ∧
  (3 ≤ m → 2 ≤ k → s 1 = t 1) ∧
  (4 ≤ m → ∀ x, read4 s (q x) = read4 t (q x))

/-- Agreement of the incompatible quartet, the no-inside-cherry event
and the outside-middle probabilities, with their context coefficients. -/
def matchesProbes {k : ℕ} (m : ℕ) (q : Fin k → ℝ) (a b w : ℝ)
    (u : Fin k → ℝ) (ps qs : List Segment) : Prop :=
  (2 ≤ m → 2 ≤ k → a*product3 ps 1 1 = a*product3 qs 1 1) ∧
  (3 ≤ m → 2 ≤ k → b*product3 ps 0 0 = b*product3 qs 0 0) ∧
  (4 ≤ m → ∀ x, u x + w*(act (product4 ps) (profile (q x)) 0 - 1/3) =
    u x + w*(act (product4 qs) (profile (q x)) 0 - 1/3))

end TwoCycleChains
