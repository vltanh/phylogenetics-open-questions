module

public import TomCompletion.Defs

@[expose] public section
namespace TomCompletion

noncomputable section

variable {I : Type*}

/-- Compare rooted overlaps sharing an observation. -/
def belowLabel (G : I → I → ℝ) (ε : ℝ) (p : I × I) (c : I) : Prop :=
  G p.1 p.2 - G p.1 c ≤ 2 * ε ∧ G p.1 p.2 - G p.2 c ≤ 2 * ε

def belowPair (G : I → I → ℝ) (ε : ℝ) (p q : I × I) : Prop :=
  belowLabel G ε p q.1 ∧ belowLabel G ε p q.2

def samePair (G : I → I → ℝ) (ε : ℝ) (p q : I × I) : Prop :=
  ∀ c, belowLabel G ε p c ↔ belowLabel G ε q c

def edgePair (G : I → I → ℝ) (ε : ℝ) (p q : I × I) : Prop :=
  belowPair G ε p q ∧ ¬ samePair G ε p q ∧
    ∀ s, belowPair G ε p s → belowPair G ε s q →
      samePair G ε s p ∨ samePair G ε s q

/-- Strict ancestor with a representative sharing an endpoint of the target pair. -/
def onList {V : Type*} [SemilatticeInf V] {X : Set V}
    (a b : X) (p : V) : Prop :=
  p < a.val ⊓ b.val ∧ ∃ x c : X, (x = a ∨ x = b) ∧ x.val ⊓ c.val = p

end

end TomCompletion
