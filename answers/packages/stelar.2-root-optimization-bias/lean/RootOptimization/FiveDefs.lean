import RootOptimization.Defs

set_option autoImplicit false

noncomputable section

namespace RootOptimization

abbrev Forest := List (Tree (Fin 5))
abbrev RootLaw := List (Tree (Fin 5) × ℚ)

/-- Every merger involving the first lineage, with every other lineage retained. -/
def pairWith (a : Tree (Fin 5)) : Forest → List Forest
  | [] => []
  | b :: bs => (Tree.fork a b :: bs) :: (pairWith a bs).map (fun fs => b :: fs)

/-- All unordered lineage pairs, each exactly once. -/
def pairMerges : Forest → List Forest
  | [] => []
  | a :: fs => pairWith a fs ++ (pairMerges fs).map (fun gs => a :: gs)

/-- Root-population Kingman genealogy: choose an unordered pair uniformly,
merge it, and repeat. Five steps suffice for the five initial lineages. -/
def rootLaw : ℕ → Forest → RootLaw
  | _, [] => []
  | _, [t] => [(t, 1)]
  | 0, _ => []
  | k + 1, a :: b :: fs =>
      let next := pairMerges (a :: b :: fs)
      next.flatMap fun gs =>
        (rootLaw k gs).map fun z => (z.1, z.2 / (next.length : ℚ))

def fiveTruth : Tree (Fin 5) :=
  .fork (.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2))
    (.fork (.leaf 3) (.leaf 4))

def fiveCompetitor : Tree (Fin 5) :=
  .fork (.leaf 0) (.fork (.leaf 1) (.fork (.leaf 2) (.fork (.leaf 3) (.leaf 4))))

/-- The two possible ABC states after ab has already coalesced, followed by
the seven states after it has not: 0,1,2 mergers on the ABC branch. -/
def leftForest (i : Fin 9) : Forest :=
  if i = 0 then [.fork (.leaf 0) (.leaf 1), .leaf 2]
  else if i = 1 then [.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)]
  else if i = 2 then [.leaf 0, .leaf 1, .leaf 2]
  else if i = 3 then [.fork (.leaf 0) (.leaf 1), .leaf 2]
  else if i = 4 then [.fork (.fork (.leaf 0) (.leaf 1)) (.leaf 2)]
  else if i = 5 then [.fork (.leaf 0) (.leaf 2), .leaf 1]
  else if i = 6 then [.fork (.fork (.leaf 0) (.leaf 2)) (.leaf 1)]
  else if i = 7 then [.fork (.leaf 1) (.leaf 2), .leaf 0]
  else [.fork (.fork (.leaf 1) (.leaf 2)) (.leaf 0)]

def rightForest (j : Fin 2) : Forest :=
  if j = 0 then [.leaf 3, .leaf 4] else [.fork (.leaf 3) (.leaf 4)]

/-- u is ab-stem survival, x is ABC-branch survival. -/
def leftWeight (u x : ℝ) (i : Fin 9) : ℝ :=
  if i = 0 then (1 - u) * x
  else if i = 1 then (1 - u) * (1 - x)
  else if i = 2 then u * x ^ 3
  else if i = 3 ∨ i = 5 ∨ i = 7 then u * (x - x ^ 3) / 2
  else u * (2 - 3 * x + x ^ 3) / 6

def rightWeight (y : ℝ) (j : Fin 2) : ℝ := if j = 0 then y else 1 - y

def rootMass (i : Fin 9) (j : Fin 2) : ℚ :=
  ((rootLaw 5 (leftForest i ++ rightForest j)).map Prod.snd).sum

def rootExpectation (S : Tree (Fin 5)) (i : Fin 9) (j : Fin 2) : ℚ :=
  ((rootLaw 5 (leftForest i ++ rightForest j)).map
    (fun z => z.2 * (optimizedScore2 S z.1 : ℚ) / 2)).sum

def rootGap (i : Fin 9) (j : Fin 2) : ℚ :=
  rootExpectation fiveCompetitor i j - rootExpectation fiveTruth i j

def rootGapTable (i : Fin 9) (j : Fin 2) : ℚ :=
  if i = 0 ∨ i = 3 then (if j = 0 then 8 / 3 else 0)
  else if i = 1 ∨ i = 4 then 0
  else if i = 2 then (if j = 0 then 34 / 15 else -(2 / 3))
  else if i = 5 then (if j = 0 then 5 / 3 else -1)
  else if i = 7 then (if j = 0 then 1 else -1)
  else -1

def fiveExpected (u x y : ℝ) (S : Tree (Fin 5)) : ℝ :=
  ∑ i : Fin 9, ∑ j : Fin 2,
    leftWeight u x i * rightWeight y j * (rootExpectation S i j : ℝ)

end RootOptimization
