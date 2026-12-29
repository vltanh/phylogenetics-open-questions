module
public import WindowPooling.CopyDefs

@[expose] public section
namespace WindowPooling

abbrev Pattern := Fin 4 → Fin 2

/-- Binary quartet pattern classified by the split pairing taxon 0 with taxon 1, 2 or 3. -/
def category (x : Pattern) : Category :=
  if x 0 = x 1 ∧ x 2 = x 3 ∧ x 0 ≠ x 2 then 1 else
  if x 0 = x 2 ∧ x 1 = x 3 ∧ x 0 ≠ x 1 then 2 else
  if x 0 = x 3 ∧ x 1 = x 2 ∧ x 0 ≠ x 1 then 3 else 0

def transition (a b : Fin 2) : ℚ := if a = b then 3/4 else 1/4

/-- Uniform root, internal and pendant fidelities all one half. -/
def patternLaw (g : Vote) (x : Pattern) : ℚ :=
  ∑ a : Fin 2, ∑ b : Fin 2, (1/2) * transition a b *
    ∏ i : Fin 4, transition (if i = 0 ∨ i = g.succ then a else b) (x i)

/-- The tabulated lower endpoint, measured in thousandths of unit probability. -/
def lowerTick (L : ℕ) : ℕ :=
  [43,142,211,263,305,338,366,389,409][L - 7]?.getD 0

end WindowPooling
