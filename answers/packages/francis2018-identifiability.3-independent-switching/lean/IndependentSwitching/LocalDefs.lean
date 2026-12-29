module

public import IndependentSwitching.PersistentDefs

@[expose] public section

noncomputable section
open scoped Classical BigOperators

namespace IndependentSwitching

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {S : Set X} {a : A} {K : Type*}

def conditionalDistance (C : Channel S a) (p : Switches C.r) (x : Persistent p → Bool)
    (i : ActivePair S) (y : Fresh p → Bool) : ℕ :=
  distance C (joinBits p x y) i

/-- Some path gains one or two edges depending on a single fresh coordinate. -/
def shortSwing (C : Channel S a) (p : Switches C.r) : Prop :=
  ∃ (x : Persistent p → Bool) (i : ActivePair S) (k : Fresh p) (n d : ℕ),
    0 < d ∧ d ≤ 2 ∧
    ∀ y, conditionalDistance C p x i y = (if y k then n+d else n)

/-- Integer path profiles at an ordinary cherry, a selected or triangular hybrid cherry,
or a hybrid cherry whose parents are both children of the root. -/
def localPeel (C : Channel S a) (p : Switches C.r) : Prop :=
  ∃ (x : Persistent p → Bool) (i : ActivePair S),
    (∀ y, conditionalDistance C p x i y = 2) ∨
    (∃ j : ActivePair S,
      (∀ y, conditionalDistance C p x j y ≤ conditionalDistance C p x i y ∧
        conditionalDistance C p x i y ≤ conditionalDistance C p x j y + 1) ∧
      ∃ y, conditionalDistance C p x j y < conditionalDistance C p x i y) ∨
    (∃ (j : ActivePair S) (k : Fresh p) (o : Bool) (n : ℕ), ∀ y,
      conditionalDistance C p x i y = n+1 ∧
      conditionalDistance C p x j y = (if y k = o then n+2 else n))

end IndependentSwitching
