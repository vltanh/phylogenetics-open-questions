module

public import Mathlib.Tactic
public import Mathlib.Data.Finset.Prod

/-! Concrete one-residue alignments. A row's sole residue is placed in a natural-numbered
column. Unused columns are harmless all-gap columns. Two maps represent the rows containing
letter A and those containing letter B. No bound is placed on the new alignment width. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace RowBarrier

inductive Letter where
  | gap | a | b
  deriving DecidableEq

/-- The genuine three-symbol scoring metric; g is a residue-gap cost, d a mismatch cost. -/
def symbolCost (g d : ℚ) : Letter → Letter → ℚ
  | .gap, .gap | .a, .a | .b, .b => 0
  | .a, .b | .b, .a => d
  | _, _ => g

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def pairs (α β : Type*) [Fintype α] [Fintype β] : Finset (α × β) :=
  Finset.univ ×ˢ Finset.univ

def separated (a : α → ℕ) : Finset (α × α) :=
  (pairs α α).filter (fun z => a z.1 ≠ a z.2)

def matched (a : α → ℕ) (b : β → ℕ) : Finset (α × β) :=
  (pairs α β).filter (fun z => a z.1 = b z.2)

def moved (a : α → ℕ) (c : ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i ≠ c)

def fixed (a : α → ℕ) (c : ℕ) : Finset α :=
  Finset.univ.filter (fun i => a i = c)

/-- Literal sum of induced pair costs. Within each letter class, ordered pairs are
counted with factor 1/2; diagonal terms vanish. Across classes every pair occurs once.
If residues occupy different columns, their pair projection has two residue-gap columns. -/
def score (g d : ℚ) (a : α → ℕ) (b : β → ℕ) : ℚ :=
  (∑ z ∈ pairs α α, if a z.1 = a z.2 then 0 else 2 * g) / 2 +
  (∑ z ∈ pairs β β, if b z.1 = b z.2 then 0 else 2 * g) / 2 +
  ∑ z ∈ pairs α β, if a z.1 = b z.2 then d else 2 * g

/-- Algebraic count form, proved equal to the literal score in score_eq_counts. -/
def countScore (g d : ℚ) (a : α → ℕ) (b : β → ℕ) : ℚ :=
  g * ((separated a).card + (separated b).card : ℚ) +
  2 * g * (Fintype.card α : ℚ) * (Fintype.card β : ℚ) -
  (2 * g - d) * ((matched a b).card : ℚ)

def changes (a : α → ℕ) (b : β → ℕ) (c e : ℕ) : ℕ :=
  (moved a c).card + (moved b e).card

def baseline (g : ℚ) (p q : ℕ) : ℚ := 2 * g * p * q

def drift (g d : ℚ) (p q : ℕ) : ℚ :=
  2 * g * p - (2 * g - d) * q

def increment (g D : ℚ) (k : ℕ) : ℚ := (k : ℚ) * (D - 2 * g * k)

/-- An explicit simultaneous row-gap insertion: selected A residues move to the B column. -/
def transfer (S : Finset α) (c e : ℕ) (i : α) : ℕ :=
  if i ∈ S then e else c

/-- Scores achieved by arbitrary reoptimization of at most k rows, preserving the
two frozen columns c and e. New residues may occupy any natural-numbered columns. -/
def attainable (g d : ℚ) (c e k : ℕ) : Set ℚ :=
  {v | ∃ (a : α → ℕ) (b : β → ℕ), changes a b c e ≤ k ∧ score g d a b = v}

end RowBarrier
-- END SHARED DEFINITIONS
