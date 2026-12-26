import Mathlib

set_option autoImplicit false

noncomputable section

namespace RootOptimization

/-- A literal rooted, ordered binary tree; score is insensitive to child order. -/
inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq, Repr

namespace Tree

def map {α β : Type*} (f : α → β) : Tree α → Tree β
  | .leaf x => .leaf (f x)
  | .fork l r => .fork (map f l) (map f r)

def leaves {α : Type*} : Tree α → List α
  | .leaf x => [x]
  | .fork l r => leaves l ++ leaves r

def contains {α : Type*} [DecidableEq α] : Tree α → α → Bool
  | .leaf a, x => decide (a = x)
  | .fork l r, x => contains l x || contains r x

/-- The pair x,y has a more recent ancestor than either has with z. -/
def displays {α : Type*} [DecidableEq α] : Tree α → α → α → α → Bool
  | .leaf _, _, _, _ => false
  | .fork l r, x, y, z =>
      (contains l x && contains l y && contains r z) ||
      (contains r x && contains r y && contains l z) ||
      displays l x y z || displays r x y z

/-- Root on each edge reached by walking into `inside`, with `outside` attached. -/
def edgeRoots {α : Type*} : Tree α → Tree α → List (Tree α)
  | .leaf a, outside => [.fork (.leaf a) outside]
  | .fork l r, outside =>
      .fork (.fork l r) outside ::
        (edgeRoots l (.fork r outside) ++ edgeRoots r (.fork l outside))

/-- Both walks cover every edge of the underlying unrooted binary tree.
The original root edge occurs twice, harmlessly. -/
def allRoots {α : Type*} : Tree α → List (Tree α)
  | .leaf a => [.leaf a]
  | .fork l r => edgeRoots l r ++ edgeRoots r l

end Tree

/-- Twice the ordinary number of agreeing resolved triplets. -/
def score2 {α : Type*} [Fintype α] [DecidableEq α] (S G : Tree α) : ℕ :=
  ∑ x : α, ∑ y : α, ∑ z : α,
    if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        S.displays x y z = true ∧ G.displays x y z = true then 1 else 0

def listMax : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (listMax xs)

def optimizedScore2 {α : Type*} [Fintype α] [DecidableEq α]
    (S G : Tree α) : ℕ :=
  listMax (G.allRoots.map (score2 S))

def quartetOrder (q : Fin 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  if q = 0 then (0, 1, 2, 3)
  else if q = 1 then (0, 2, 1, 3)
  else (0, 3, 1, 2)

/-- r=0 is the central root, r=1,...,4 the four pendant roots. -/
def quartet (q : Fin 3) (r : Fin 5) : Tree (Fin 4) :=
  let (a,b,c,d) := quartetOrder q
  if r = 0 then .fork (.fork (.leaf a) (.leaf b)) (.fork (.leaf c) (.leaf d))
  else if r = 1 then .fork (.leaf a) (.fork (.leaf b) (.fork (.leaf c) (.leaf d)))
  else if r = 2 then .fork (.leaf b) (.fork (.leaf a) (.fork (.leaf c) (.leaf d)))
  else if r = 3 then .fork (.leaf c) (.fork (.leaf d) (.fork (.leaf a) (.leaf b)))
  else .fork (.leaf d) (.fork (.leaf c) (.fork (.leaf a) (.leaf b)))

def triple (i : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if i = 0 then (0, 1, 2)
  else if i = 1 then (0, 1, 3)
  else if i = 2 then (0, 2, 3)
  else (1, 2, 3)

def agreement (S G : Tree (Fin 4)) (i : Fin 4) : ℕ :=
  let (x,y,z) := triple i
  (if S.displays x y z && G.displays x y z then 1 else 0) +
  (if S.displays x z y && G.displays x z y then 1 else 0) +
  (if S.displays y z x && G.displays y z x then 1 else 0)

def quartetScore (S G : Tree (Fin 4)) : ℕ := ∑ i : Fin 4, agreement S G i

def best (q : Fin 3) (r : Fin 5) (g : Fin 3) : ℕ :=
  listMax (List.ofFn fun j : Fin 5 => quartetScore (quartet q r) (quartet g j))

/-- Macrotriples containing taxon 0 have a copies; the other triple has one. -/
def weightedScore (a : ℕ) (S G : Tree (Fin 4)) : ℕ :=
  ∑ i : Fin 4, (if i = 3 then 1 else a) * agreement S G i

def weightedBest (a : ℕ) (r : Fin 5) (g : Fin 3) : ℕ :=
  listMax (List.ofFn fun j : Fin 5 => weightedScore a (quartet 0 r) (quartet g j))

def expected (p : Fin 3 → ℝ) (q : Fin 3) (r : Fin 5) : ℝ :=
  ∑ g : Fin 3, p g * best q r g

def IsProbability (p : Fin 3 → ℝ) : Prop :=
  (∀ g, 0 ≤ p g) ∧ ∑ g : Fin 3, p g = 1

def IsModal (p : Fin 3 → ℝ) (q : Fin 3) : Prop := ∀ g, p g ≤ p q

def IsMaximizer (p : Fin 3 → ℝ) (q : Fin 3) (r : Fin 5) : Prop :=
  ∀ g s, expected p g s ≤ expected p q r

def sampleScore (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) : ℕ :=
  (xs.map (best q r)).sum

def SampleMaximizer (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) : Prop :=
  ∀ g s, sampleScore xs g s ≤ sampleScore xs q r
instance (xs : List (Fin 3)) (q : Fin 3) (r : Fin 5) :
    Decidable (SampleMaximizer xs q r) :=
  inferInstanceAs (Decidable (∀ (g : Fin 3) (s : Fin 5),
    sampleScore xs g s ≤ sampleScore xs q r))


def count (xs : List (Fin 3)) (q : Fin 3) : ℕ :=
  (xs.filter (fun x => decide (x = q))).length

/-- Finite independent categorical law, with exactly m loci. -/
def law {m : ℕ} (p : Fin 3 → ℝ) (xs : Fin m → Fin 3) : ℝ :=
  ∏ i : Fin m, p (xs i)

def eventMass {m : ℕ} (p : Fin 3 → ℝ) (E : (Fin m → Fin 3) → Prop)
    [DecidablePred E] : ℝ := ∑ xs : Fin m → Fin 3, if E xs then law p xs else 0

/-- Survival probability z of both internal populations in the balanced quartet. -/
def mscLaw (z : ℝ) (g : Fin 3) : ℝ :=
  if g = 0 then 1 - 2 * z / 3 else z / 3

/-- The six equally likely first pairs give each of the three splits twice. -/
def ancestralSplit (j : Fin 6) : Fin 3 :=
  if j = 0 ∨ j = 1 then 0 else if j = 2 ∨ j = 3 then 1 else 2

/-- Explicit finite reduction of the balanced quartet MSC: two branch survivals,
followed, only if both survive, by the first root-population pair. -/
def fromEpochs (u v : ℝ) (g : Fin 3) : ℝ :=
  ∑ b : Bool, ∑ c : Bool, ∑ j : Fin 6,
    (if b then u else 1 - u) * (if c then v else 1 - v) / 6 *
      (if (if b && c then ancestralSplit j else 0) = g then 1 else 0)

end RootOptimization
