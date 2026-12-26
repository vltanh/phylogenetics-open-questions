module
public import FragmentRefinement.Defs

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

/-- Forget all lengths, retaining the written order of children. -/
def DepthTree.erase : DepthTree X → DepthTree X
  | .leaf x _ => .leaf x 0
  | .fork _ l r => .fork 0 l.erase r.erase

/-- Equality of rooted leaf-labelled topology up to exchanging children. -/
def Matches : DepthTree X → DepthTree X → Prop
  | .leaf i _, .leaf j _ => i = j
  | .fork _ a b, .fork _ x y =>
    (Matches a x ∧ Matches b y) ∨ (Matches a y ∧ Matches b x)
  | _, _ => False

def Identified (lower : ℝ) (tip : X → ℝ) (obs : Observations X) (t : DepthTree X) :=
  ∀ u, Realizes t.leaves lower tip obs u → Matches t u

def Forced (tip : X → ℝ) (obs : Observations X) : DepthTree X → ℝ → Prop
  | .leaf _ _, _ => True
  | .fork h a b, lower =>
    UniqueSplit (a.leaves ∪ b.leaves) lower tip obs ∧
    Forced tip obs a h ∧ Forced tip obs b h

end FragmentRefinement
