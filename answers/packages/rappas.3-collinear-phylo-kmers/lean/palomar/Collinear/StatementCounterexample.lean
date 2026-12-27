import Collinear.StatementDefs

-- BEGIN COUNTEREXAMPLE DEFINITIONS
open scoped NNReal

namespace Collinear
noncomputable section

abbrev DNA := Fin 4

/-- The preferred base has probability 1/2; each other base has probability 1/6. -/
def emit (c a : DNA) : ℝ≥0 := if c = a then 1 / 2 else 1 / 6

/-- Restricted to positions 0,...,2k-1, this is A^k C A^(k-1). -/
def centerS (k i : ℕ) : DNA := if i = k then 1 else 0

/-- Restricted to positions 0,...,2k-1, this is A^(k-1) C A^k. -/
def centerT (k i : ℕ) : DNA := if i + 1 = k then 1 else 0

def windowScore (center : ℕ → DNA) (k j : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  ∏ t : Fin k, emit (center (j + t.val)) (word t)

/-- There are exactly k+1 length-k windows in a length-2k profile. -/
def dbScore (center : ℕ → DNA) (k : ℕ) (word : Fin k → DNA) : ℝ≥0 :=
  (Finset.range (k + 1)).sup fun j => windowScore center k j word

def dbVector (center : ℕ → DNA) (k : ℕ) : (Fin k → DNA) → ℝ≥0 :=
  fun word => dbScore center k word

/-- Full ordered matching of preferred symbols, without reusing either position. -/
def FullCollinear (query reference : ℕ → DNA) (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin n, StrictMono f ∧
    ∀ i : Fin n, query i.val = reference (f i).val

end
end Collinear
-- END COUNTEREXAMPLE DEFINITIONS
