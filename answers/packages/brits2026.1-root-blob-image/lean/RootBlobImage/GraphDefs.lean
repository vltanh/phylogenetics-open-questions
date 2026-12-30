module

public import RootBlobImage.Defs

@[expose] public section
noncomputable section

namespace RootBlobImage

inductive Vertex where
  | u | v | hL | hR | left | right | a | b | c | d
  deriving DecidableEq

/-- Only undirected candidate edges. Directed reticulation edges are all in the core. -/
inductive RootEdge where
  | uv | hL_left | hR_right | left_a | left_b | right_c | right_d
  deriving DecidableEq

def ends : RootEdge → Vertex × Vertex
  | .uv => (.u,.v)
  | .hL_left => (.hL,.left)
  | .hR_right => (.hR,.right)
  | .left_a => (.left,.a)
  | .left_b => (.left,.b)
  | .right_c => (.right,.c)
  | .right_d => (.right,.d)

/- Directed hybrid edges occur only in their forward direction; the other
edges may be traversed both ways while testing potential root positions. -/
def steps : List (Vertex × Vertex) :=
  [(.u,.v),(.v,.u),(.u,.hL),(.v,.hL),(.u,.hR),(.v,.hR),
   (.hL,.left),(.left,.hL),(.hR,.right),(.right,.hR),
   (.left,.a),(.a,.left),(.left,.b),(.b,.left),
   (.right,.c),(.c,.right),(.right,.d),(.d,.right)]

def Step (i j : Vertex) : Prop := (i,j) ∈ steps
def InCore (z : Vertex) : Prop := z = .u ∨ z = .v

inductive Reach : Vertex → Vertex → Prop
  | refl (i : Vertex) : Reach i i
  | step {i j k : Vertex} : Step i j → Reach j k → Reach i k

def RootReachable (e : RootEdge) : Prop :=
  ∀ z, Reach (ends e).1 z ∨ Reach (ends e).2 z

end RootBlobImage
