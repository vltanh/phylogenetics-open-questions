module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace OracleGuide

abbrev DNA := Fin 4
abbrev Word := List DNA
abbrev Column := Fin 4 → Option DNA
abbrev PairColumn := Option DNA × Option DNA
abbrev EdgeAlignment := Fin 5 → List PairColumn
abbrev Alignment := List (Fin 6 → Option DNA)

/-- The partner of taxon zero identifies each of the three quartets. -/
inductive Quartet
  | ab
  | ac
  | ad
  deriving DecidableEq

def partner : Quartet → Fin 4
  | .ab => 1
  | .ac => 2
  | .ad => 3

def edges (q : Quartet) (e : Fin 5) : Fin 6 × Fin 6 :=
  if h : e.val < 4 then
    let i : Fin 4 := ⟨e.val, h⟩
    (if i = 0 ∨ i = partner q then 4 else 5, Fin.castLE (by decide) i)
  else (4, 5)

def raw : Fin 4 → Word :=
  ![[1,1,0,1,1], [1,1,1,1,1], [1,1,0,1,1,0], [1,1,1,1,0]]

def labels (x y : Word) : Fin 6 → Word :=
  ![raw 0, raw 1, raw 2, raw 3, x, y]

def firstProjection : List Column :=
  [![some 1,some 1,some 1,some 1], ![some 1,some 1,some 1,some 1],
   ![none,none,some 0,none], ![some 0,some 1,some 1,some 1],
   ![some 1,some 1,some 1,some 1], ![some 1,some 1,some 0,some 0]]

def secondProjection : List Column :=
  [![some 1,some 1,some 1,some 1], ![some 1,some 1,some 1,some 1],
   ![some 0,some 1,some 0,some 1], ![some 1,some 1,some 1,some 1],
   ![some 1,some 1,some 1,some 0], ![none,none,some 0,none]]

def nonemptyPair (col : PairColumn) : Bool :=
  col.1.isSome || col.2.isSome

def matchesLabels (q : Quartet) (x y : Word) (a : EdgeAlignment) : Prop :=
  ∀ e, (a e).all nonemptyPair = true ∧
    (a e).filterMap Prod.fst = labels x y (edges q e).1 ∧
    (a e).filterMap Prod.snd = labels x y (edges q e).2

noncomputable def affine (opening extend mismatch : ℝ) :
    Option Bool → List PairColumn → ℝ
  | _, [] => 0
  | last, (some a, some b) :: rest =>
    (if a = b then 0 else mismatch) + affine opening extend mismatch none rest
  | last, (some _, none) :: rest =>
    (if last = some true then 0 else opening) + extend +
      affine opening extend mismatch (some true) rest
  | last, (none, some _) :: rest =>
    (if last = some false then 0 else opening) + extend +
      affine opening extend mismatch (some false) rest
  | last, (none, none) :: rest => affine opening extend mismatch last rest

noncomputable def totalCost (g₀ gₑ m : ℝ) (a : EdgeAlignment) : ℝ :=
  ∑ e, affine g₀ gₑ m none (a e)

def projectedEdges (q : Quartet) (a : Alignment) : EdgeAlignment :=
  fun e => ((a.map fun c => (c (edges q e).1, c (edges q e).2)).filter nonemptyPair)

def projection (a : Alignment) : List Column :=
  (a.map fun c i => c (Fin.castLE (by decide) i)).filter
    (fun c => (List.finRange 4).any fun i => (c i).isSome)

def canonicalLabels : Bool → Word × Word
  | false => (raw 1, raw 3)
  | true => (raw 0, raw 1)

def witnessGuide (second : Bool) : Quartet := if second then .ac else .ab

def witnessProjection (second : Bool) : List Column :=
  if second then secondProjection else firstProjection

noncomputable def transition (q : ℝ) (a b : DNA) : ℝ :=
  (if a = b then q else 0) + (1 - q) / 4

noncomputable def residueProbability (T : Quartet) (q : Fin 5 → ℝ) (column : Column) : ℝ :=
  ∑ state : Fin 6 → DNA,
    if ∀ i : Fin 4, ∀ b, column i = some b → state (Fin.castLE (by decide) i) = b
    then (1 / 4) * ∏ e, transition (q e) (state (edges T e).1) (state (edges T e).2)
    else 0

noncomputable def likelihood (T : Quartet) (q : Fin 5 → ℝ) (a : List Column) : ℝ :=
  (a.map (residueProbability T q)).prod

def inCube (q : Fin 5 → ℝ) : Prop := ∀ e, 0 ≤ q e ∧ q e ≤ 1

def interior (q : Fin 5 → ℝ) : Prop := ∀ e, 0 < q e ∧ q e < 1

noncomputable def fit : Fin 5 → ℝ := ![3/4, 255/256, 255/256, 255/256, 3/4]

abbrev Homology := (Fin 4 × ℕ) × (Fin 4 × ℕ)

def offset (a : List Column) (k : ℕ) (i : Fin 4) : ℕ :=
  ((a.take k).filter (fun c => (c i).isSome)).length

noncomputable def homologies (a : List Column) : Finset Homology := by
  classical
  exact Finset.univ.biUnion fun k : Fin a.length =>
    (Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun p => p.1 < p.2 ∧ (a[k.val] p.1).isSome ∧ (a[k.val] p.2).isSome)
      |>.image (fun p => ((p.1, offset a k.val p.1), (p.2, offset a k.val p.2)))

noncomputable def lossColumnProbability (T : Quartet) (q : Fin 5 → ℝ)
    (retain : Fin 4 → ℝ) (c : Column) : ℝ :=
  residueProbability T q c *
    ∏ i, if (c i).isSome then retain i else 1 - retain i

end OracleGuide
