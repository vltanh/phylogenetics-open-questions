import PIPLength.Defs

-- BEGIN SHARED DEFINITIONS
namespace PIPLength

noncomputable section

/-- Finite maximum with zero included, including the empty frontier. -/
def maxZero : List ℝ → ℝ
  | [] => 0
  | a :: as => max a (maxZero as)

structure FrontierEntry (α β : Type*) where
  left : List α
  right : List β
  weight : ℝ

def FrontierEntry.scale {α β : Type*} (c : ℝ) (e : FrontierEntry α β) :
    FrontierEntry α β := ⟨e.left, e.right, c * e.weight⟩

def FrontierEntry.key {α β : Type*} (e : FrontierEntry α β) : List α × List β :=
  (e.left, e.right)

def FrontierEntry.bound {α β : Type*} (w : Weights α β) (k : ℕ)
    (e : FrontierEntry α β) : ℝ :=
  e.weight * suffixBound w e.left e.right k

/-- Literal expansion over all legal prefixes of the requested length.
Completed states are omitted, because only longer completions need bounding. -/
def prefixFrontier {α β : Type*} (w : Weights α β) :
    ℕ → ℕ → List α → List β → List (FrontierEntry α β)
  | 0, k, x, y => if x.isEmpty && y.isEmpty then [] else [⟨x, y, 1⟩]
  | h + 1, k, [], [] => []
  | h + 1, k, a :: x, [] =>
      (prefixFrontier w h (k + 1) x []).map
        (FrontierEntry.scale (w.left a / ((k + 1 : ℕ) : ℝ)))
  | h + 1, k, [], b :: y =>
      (prefixFrontier w h (k + 1) [] y).map
        (FrontierEntry.scale (w.right b / ((k + 1 : ℕ) : ℝ)))
  | h + 1, k, a :: x, b :: y =>
      (prefixFrontier w h (k + 1) x y).map
        (FrontierEntry.scale (w.pair a b / ((k + 1 : ℕ) : ℝ))) ++
      ((prefixFrontier w h (k + 1) x (b :: y)).map
        (FrontierEntry.scale (w.left a / ((k + 1 : ℕ) : ℝ))) ++
      (prefixFrontier w h (k + 1) (a :: x) y).map
        (FrontierEntry.scale (w.right b / ((k + 1 : ℕ) : ℝ))))
termination_by h _ _ _ => h

def groupedValues {γ κ : Type*} [DecidableEq κ] (xs : List γ)
    (key : γ → κ) (value : γ → ℝ) (q : κ) : List ℝ :=
  (xs.filter fun a => decide (key a = q)).map value

def frontierStates {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List (FrontierEntry α β)) : List (List α × List β) :=
  (xs.map FrontierEntry.key).dedup

/-- The best prefix coefficient at a residual-input state. -/
def prefixBest {α β : Type*} [DecidableEq α] [DecidableEq β]
    (xs : List (FrontierEntry α β)) (q : List α × List β) : ℝ :=
  maxZero (groupedValues xs FrontierEntry.key FrontierEntry.weight q)

/-- One term per distinct residual state, exactly the forward-layer scan. -/
def forwardScan {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Weights α β) (k : ℕ) (xs : List (FrontierEntry α β)) : ℝ :=
  maxZero ((frontierStates xs).map fun q =>
    prefixBest xs q * suffixBound w q.1 q.2 k)

end
end PIPLength
-- END SHARED DEFINITIONS
