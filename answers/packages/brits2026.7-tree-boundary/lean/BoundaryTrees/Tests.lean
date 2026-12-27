module

public import BoundaryTrees.Shapes

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def powerIndex (U : Signal X) (r : X → Character) :=
  ∏ g, U g ^ (∏ x, signBit (r x) (g x))

def powerSplit (U : Signal X) (s : Finset X) (h : Character) :=
  ∏ d, powerIndex U (atom s d) ^ (signBit d h - 1)

def singleTree (o : X) (D : Law) (Q : Signal X) :=
  ∃ t : TreeSplits X o, Q ∈ D.slice t.sides one

def star (Q : Character → Character → Character → ℝ) :=
  ∃ L R Z : Spectrum, positiveNormalized L ∧ positiveNormalized R ∧
  positiveNormalized Z ∧ ∀ g h t, g+h+t = 0 → Q g h t = L g * R h * Z t

def pendantTriple (f A B l r z : Spectrum) (g h t : Character) :=
  threePort f A B g h t * (l g * r h * z t)

end
end BoundaryTrees
