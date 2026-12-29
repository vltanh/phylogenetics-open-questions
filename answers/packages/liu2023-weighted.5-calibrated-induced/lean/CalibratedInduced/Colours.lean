module
public import CalibratedInduced.Defs
@[expose] public noncomputable section
namespace CalibratedInduced

/-- The binary subtree beyond a fixed black leaf. A red leaf has value true. -/
inductive ColourTree where
  | leaf (red : Bool)
  | fork (left right : ColourTree)

namespace ColourTree

def leaves : ColourTree → ℕ
  | leaf _ => 1
  | fork U V => U.leaves + V.leaves

def hasRed : ColourTree → Prop
  | leaf b => b = true
  | fork U V => U.hasRed ∨ V.hasRed

def allRed : ColourTree → Prop
  | leaf b => b = true
  | fork U V => U.allRed ∧ V.allRed

/-- Some descendant subtree contains precisely the red leaves. -/
def displayed : ColourTree → Prop
  | leaf b => b = true
  | fork U V => (U.allRed ∧ V.allRed) ∨
      (U.displayed ∧ ¬ V.hasRed) ∨ (¬ U.hasRed ∧ V.displayed)

/-- Probability of reaching red by choosing each successive child uniformly. -/
def redMass : ColourTree → ℝ
  | leaf b => if b then 1 else 0
  | fork U V => (U.redMass + V.redMass) / 2

/-- Sum of the pair coefficients for different colours inside the subtree. -/
def internalScore : ColourTree → ℝ
  | leaf _ => 0
  | fork U V => U.internalScore + V.internalScore +
      (U.redMass * (1 - V.redMass) + V.redMass * (1 - U.redMass)) / 2

/-- The black leaf outside the subtree contributes the red mass. -/
def splitScore (T : ColourTree) : ℝ := T.internalScore + T.redMass

end ColourTree
end CalibratedInduced
