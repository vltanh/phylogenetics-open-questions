module

public import NelpPairs.Defs

@[expose] public section

namespace NelpPairs.Mixed

open scoped Classical
noncomputable section

/-- Positive stem, increment, branch and terminal lengths. -/
structure Params where
  c : ℝ
  d : ℝ
  l : ℝ
  x : ℝ
  y : ℝ
  hc : 0 < c
  hd : 0 < d
  hl : 0 < l
  hx : 0 < x
  hy : 0 < y

abbrev V := Vert 7
abbrev Path := WeightedPath 7

def tips : Fin 2 ↪ V :=
  ⟨fun i => if i = 0 then 5 else 6, by decide⟩

/-- The indices in order denote the root, the first fork, its optional
child, the cherry parents and the labelled leaves. -/
def steps (w : Params) (mixed : Bool) : List (Step 7) :=
  if mixed then
    [(0, w.c, 1),
       (0, w.c + w.d, 1),
       (1, w.l, 3),
       (1, w.l + w.d, 4),
       (3, w.x, 5),
       (3, w.y, 6),
       (4, w.x, 5),
       (4, w.y, 6)]
  else
    [(0, w.c, 1),
       (1, w.l, 3),
       (1, w.d, 2),
       (2, w.l, 4),
       (2, w.l + w.d, 3),
       (3, w.x, 5),
       (3, w.y, 6),
       (4, w.x, 5),
       (4, w.y, 6)]

def graph (w : Params) (mixed : Bool) : Graph 7 where
  vertices := if mixed then {0,1,3,4,5,6} else Finset.univ
  root := 0
  weights u v :=
    (((steps w mixed).filter fun e => e.1 == u && e.2.2 == v).map fun e => e.2.1).toFinset

/-- A pair code records the common stem and the two pendant lengths. -/
def spectrum (w : Params) (h p q : ℝ) : Prop :=
  (h = w.c + w.l ∧ p = w.x ∧ q = w.y) ∨
  (h = w.c + w.l + w.d ∧ p = w.x ∧ q = w.y) ∨
  (h = w.c + w.l + 2*w.d ∧ p = w.x ∧ q = w.y) ∨
  ((h = w.c ∨ h = w.c + w.d) ∧
    ((p = w.l + w.x ∧ q = w.l + w.d + w.y) ∨
     (p = w.l + w.d + w.x ∧ q = w.l + w.y)))

end
end NelpPairs.Mixed
