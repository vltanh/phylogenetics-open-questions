module

public import ThresholdCutoff.GeometryDefs

@[expose] public section

namespace ThresholdCutoff

variable {X : Type}

/-- A permitted triangulation with a maximum bag size and observed diameter. -/
def Fits (d : Distance X) (b : ℕ) (t q : ℚ) (u : Distance X) (r : ℚ) : Prop :=
  SymmDist u ∧ HasElimination u r ∧
  (∀ x y, thresholdEdge d q x y → thresholdEdge u r x y) ∧
  ∀ S, Clique u r S → S.card ≤ b ∧ Clique d t S

def Affordable (d : Distance X) (b : ℕ) (t q : ℚ) : Prop :=
  ∃ u r, Fits d b t q u r

/-- Each cut may share vertices, but has no edge between its exclusive parts. -/
inductive BagCover (u : Distance X) (r : ℚ) (P : Finset X → Prop) : Finset X → Prop where
  | leaf {S} : P S → BagCover u r P S
  | split {S A B} : (∀ x ∈ S, x ∈ A ∨ x ∈ B) →
      (∀ x ∈ S, ∀ y ∈ S, x ∉ A → y ∉ B → ¬ thresholdEdge u r x y) →
      BagCover u r P A → BagCover u r P B → BagCover u r P S

/-- Pool the local four-point calls that pass the observed cutoff. -/
def Pool (d : Distance X) (q : ℚ) (P : Finset X → Prop) : Rel X :=
  fun a b c e => Covered P a b c e ∧ Input d q a b c e

end ThresholdCutoff
