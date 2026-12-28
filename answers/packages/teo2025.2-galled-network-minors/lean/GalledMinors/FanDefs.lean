module

public import GalledMinors.CutDefs
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace GalledMinors

noncomputable section

/-- The indegree-unrestricted version of a hybrid. -/
def Multiple {V : Type} (A : V → V → Prop) (v : V) : Prop :=
  ∃ x y, A x v ∧ A y v ∧ x ≠ y

inductive Fan (n : ℕ) where
  | source
  | arm (i : Fin n)
  | merge
  | bud (j : Option (Fin n))
  deriving DecidableEq, Fintype

def support {n : ℕ} : Option (Fin n) → Fan n
  | some i => .arm i
  | none => .merge

def fanArc {n : ℕ} : Fan n → Fan n → Prop
  | .source, .arm _ => True
  | .arm _, .merge => True
  | x, .bud j => x = support j
  | _, _ => False

def fanRank {n : ℕ} : Fan n → ℕ
  | .source => 0
  | .arm _ => 1
  | .merge => 2
  | .bud _ => 3

def fanTime {n : ℕ} : Fan n → ℕ
  | .source => 0
  | .arm _ => 1
  | .merge => 1
  | .bud _ => 2

def fanParents (n : ℕ) : Finset (Fan n) := Finset.univ.image Fan.arm

def fanFrame {n : ℕ} (t : Bags (Fan n)) (k : ℕ) (moral : Prop) : Prop :=
  Ready t k ∧ (∀ j b, occurs t b → Fan.bud j ∉ b) ∧
  (∀ i, pairBag t .source (.arm i) ∧ pairBag t .merge (.arm i)) ∧
  (moral → ∀ i j, pairBag t (.arm i) (.arm j))

end

end GalledMinors
