module

public import ThresholdCutoff.Model

@[expose] public section

namespace ThresholdCutoff

variable {X E : Type}

def Splits (s : X → Bool) (a b c e : X) : Prop :=
  s a = s b ∧ s c = s e ∧ s a ≠ s c

def Supports (side : E → X → Bool) (a b c e : X) : Prop :=
  ∃ i, Splits (side i) a b c e

def Compatible (side : E → X → Bool) : Prop :=
  ∀ i j a b c e, Splits (side i) a b c e → ¬ Splits (side j) a c b e

def BinaryCuts (side : E → X → Bool) : Prop :=
  ∀ a b c e, Distinct a b c e → Resolves (Supports side) a b c e

def cutPath [Fintype E] (side : E → X → Bool) (x y : X) : Finset E :=
  Finset.univ.filter fun i => side i x ≠ side i y

def cutDist [Fintype E] (side : E → X → Bool) (w : E → ℚ) : Distance X :=
  pathDistance (cutPath side) w

def Heavy (side : E → X → Bool) (w : E → ℚ) (δ : ℚ) : Prop :=
  ∀ i a b c e, Distinct a b c e → Splits (side i) a b c e → 2*δ < w i

def leftSplit (f : X → Fin 4) (x : X) : Bool := decide ((f x).val < 2)

def crossed (f : X → Fin 4) (x : X) : Bool := decide (f x = 0 ∨ f x = 2)

/-- The central cut separates colors 0 and 1 from 2 and 3.
Each other cut has one side contained in a single branch. -/
structure Around (side : E → X → Bool) (f : X → Fin 4) (k : E) : Prop where
  onto : Function.Surjective f
  central : side k = leftSplit f
  branch : ∀ c, ∃ i, i ≠ k ∧ side i = fun x => decide (f x = c)
  localCut : ∀ i, i ≠ k → ∃ c, ∀ x y, f x ≠ c → f y ≠ c → side i x = side i y

def exchange [DecidableEq E] (side : E → X → Bool) (f : X → Fin 4) (k : E) :
    E → X → Bool := Function.update side k (crossed f)

end ThresholdCutoff
