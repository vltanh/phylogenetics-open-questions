module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace WindowGapsChallenge

noncomputable section

def addCost (a b : Option ℝ) : Option ℝ := do
  let x ← a
  let y ← b
  pure (x + y)

def minCost (a b : Option ℝ) : Option ℝ :=
  match a, b with
  | none, c | c, none => c
  | some x, some y => some (min x y)

def minimumOf {σ : Type*} (allowed : σ → Prop) (cost : σ → Option ℝ)
    (result : Option ℝ) : Prop :=
  match result with
  | none => ∀ a, allowed a → cost a = none
  | some value =>
    (∃ a, allowed a ∧ cost a = some value) ∧
    ∀ a other, allowed a → cost a = some other → value ≤ other

/-- Table indices are one-based. True consumes the next base. -/
def rowDP (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ) : ℕ → ℕ → Option ℝ
  | 0, 0 => some 0
  | 0, v + 1 => addCost (rowDP gap base 0 v) (gap (v + 1))
  | u + 1, 0 => addCost (rowDP gap base u 0) (some (base (u + 1) (u + 1)))
  | u + 1, v + 1 =>
    minCost
      (addCost (rowDP gap base (u + 1) v) (gap (u + v + 2)))
      (addCost (rowDP gap base u (v + 1)) (some (base (u + v + 2) (u + 1))))
termination_by u v => u + v
decreasing_by all_goals omega

def maskCost (gap : ℕ → Option ℝ) (base : ℕ → ℕ → ℝ) :
    List Bool → ℕ → ℕ → Option ℝ
  | [], _, _ => some 0
  | false :: tail, col, used => addCost (gap (col + 1)) (maskCost gap base tail (col + 1) used)
  | true :: tail, col, used =>
    addCost (some (base (col + 1) (used + 1))) (maskCost gap base tail (col + 1) (used + 1))

def masks : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, v + 1 => (masks 0 v).map (fun tail => tail ++ [false])
  | u + 1, 0 => (masks u 0).map (fun tail => tail ++ [true])
  | u + 1, v + 1 =>
    ((masks (u + 1) v).map (fun tail => tail ++ [false])) ++
      ((masks u (v + 1)).map (fun tail => tail ++ [true]))
termination_by u v => u + v
decreasing_by all_goals omega

def pathWeight (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ) : List Bool → ℕ → ℕ → ℝ
  | [], _, _ => 1
  | false :: tail, col, used => gap (col + 1) * pathWeight gap base tail (col + 1) used
  | true :: tail, col, used => base (col + 1) (used + 1) * pathWeight gap base tail (col + 1) (used + 1)

def forward (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, v + 1 => forward gap base 0 v * gap (v + 1)
  | u + 1, 0 => forward gap base u 0 * base (u + 1) (u + 1)
  | u + 1, v + 1 =>
    forward gap base (u + 1) v * gap (u + v + 2) +
      forward gap base u (v + 1) * base (u + v + 2) (u + 1)
termination_by u v => u + v
decreasing_by all_goals omega

/-- The last two indices count letters and gaps still to place. -/
def backward (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | _, _, 0, 0 => 1
  | col, used, 0, v + 1 => gap (col + 1) * backward gap base (col + 1) used 0 v
  | col, used, u + 1, 0 =>
    base (col + 1) (used + 1) * backward gap base (col + 1) (used + 1) u 0
  | col, used, u + 1, v + 1 =>
    gap (col + 1) * backward gap base (col + 1) used (u + 1) v +
      base (col + 1) (used + 1) * backward gap base (col + 1) (used + 1) u (v + 1)
termination_by col used u v => u + v
decreasing_by all_goals omega

def gapEdgeMass (gap : ℕ → ℝ) (base : ℕ → ℕ → ℝ) (u v col : ℕ) : ℝ :=
  ∑ used ∈ Finset.range (u + 1),
    if used < col ∧ col - 1 - used < v then
      forward gap base used (col - 1 - used) * gap col *
        backward gap base col used (u - used) (v - (col - used))
    else 0

structure BlockModel (α : Type*) (h : ℕ) where
  words : Fin h → List α
  /-- The contribution, including fixed rows. None marks a prohibited column. -/
  cost : ℕ → (Fin h → Option α) → Option ℝ

def advances {h : ℕ} (used : Fin h → ℕ) (step : Fin h → Bool) : Fin h → ℕ :=
  fun i => used i + if step i then 1 else 0

def preceding {h : ℕ} (used : Fin h → ℕ) (step : Fin h → Bool) : Fin h → ℕ :=
  fun i => used i - if step i then 1 else 0

def blockEdge {α : Type*} {h : ℕ} (model : BlockModel α h) (col : ℕ)
    (used : Fin h → ℕ) (step : Fin h → Bool) : Option ℝ :=
  if ∀ i, step i = true → used i < (model.words i).length then
    model.cost col (fun i => if step i then (model.words i)[used i]? else none)
  else none

def blockDP {α : Type*} {h : ℕ} (model : BlockModel α h) :
    ℕ → (Fin h → ℕ) → Option ℝ
  | 0, used => if used = (fun _ => 0) then some 0 else none
  | col + 1, used =>
    let costs := (Finset.univ : Finset (Fin h → Bool)).toList.map fun step =>
      if ∀ i, step i = true → 0 < used i then
        let prev := preceding used step
        addCost (blockDP model col prev) (blockEdge model (col + 1) prev step)
      else none
    costs.foldr minCost none

def blockUsed {h : ℕ} (path : List (Fin h → Bool)) (used : Fin h → ℕ) : Fin h → ℕ :=
  path.foldl advances used

def blockPathCost {α : Type*} {h : ℕ} (model : BlockModel α h) :
    List (Fin h → Bool) → ℕ → (Fin h → ℕ) → Option ℝ
  | [], _, _ => some 0
  | step :: tail, col, used =>
    addCost (blockEdge model (col + 1) used step)
      (blockPathCost model tail (col + 1) (advances used step))

def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

def baseEntropy {α : Type*} [Fintype α] (c : α → ℕ) : ℝ :=
  let total := ∑ a, c a
  if total = 0 then 0
  else -(∑ a, let p := (c a : ℝ) / (total : ℝ); p * Real.logb 2 p)

def presenceEntropy {α : Type*} [Fintype α] (rows : ℕ) (c : α → ℕ) : ℝ :=
  let occupied := ∑ a, c a
  binaryEntropy ((occupied : ℝ) / (rows : ℝ))

def rowPenalty {α : Type*} {r : ℕ} (words : Fin r → List α) (width : ℕ) : ℝ :=
  (∑ i, Real.logb 2 (Nat.choose width (width - (words i).length) : ℝ)) / (r : ℝ)

abbrev Column (α : Type*) (r : ℕ) := Fin r → Option α

def counts {α : Type*} [DecidableEq α] {r : ℕ} (col : Column α r) (a : α) : ℕ :=
  (Finset.univ.filter (fun i => col i = some a)).card

def pureColumn {α : Type*} {r : ℕ} (col : Column α r) : Prop :=
  ∀ i k a b, col i = some a → col k = some b → a = b

def windowAlignment {α : Type*} {r : ℕ} (words : Fin r → List α) (width : ℕ)
    (allowEmpty : Bool) (cols : List (Column α r)) : Prop :=
  cols.length = width ∧
    (∀ i, (cols.filterMap (fun col => col i)) = words i) ∧
    (allowEmpty = false → ∀ col ∈ cols, ∃ i a, col i = some a)

def windowEntropy {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (cols : List (Column α r)) : ℝ :=
  (cols.map (fun col => baseEntropy (counts col))).sum

def supersequence {α : Type*} {r : ℕ} (words : Fin r → List α) (width : ℕ) : Prop :=
  ∃ word : List α, word.length ≤ width ∧ ∀ i, (words i).Sublist word

def trapWords (i : Fin 3) : List Bool :=
  if i.val = 0 then [false]
  else if i.val = 1 then [false, false]
  else [false, true]

def triple (a b c : Option Bool) : Column Bool 3 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

def trapAlignment : List (Column Bool 3) :=
  [triple none none (some false), triple (some false) (some false) (some true),
   triple none (some false) none]

end

end WindowGapsChallenge
