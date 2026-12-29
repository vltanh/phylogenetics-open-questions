module
public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace PolymerTempering

open scoped BigOperators

abbrev Alignment (d : ℕ) := List (Finset (Fin d))

/-- Edits of a single column or two consecutive columns. -/
inductive ColumnEdit {d : ℕ} : Alignment d → Alignment d → Prop where
  | split (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [s] [{row}, s.erase row]
  | splitRev (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [s] [s.erase row, {row}]
  | merge (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [{row}, s.erase row] [s]
  | mergeRev (s : Finset (Fin d)) (row : Fin d) (h : row ∈ s)
      (hrest : (s.erase row).Nonempty) :
      ColumnEdit [s.erase row, {row}] [s]
  | moveRight (s t : Finset (Fin d)) (row : Fin d) (hs : row ∈ s)
      (ht : row ∉ t) (hrest : (s.erase row).Nonempty) (ht' : t.Nonempty) :
      ColumnEdit [s, t] [s.erase row, insert row t]
  | moveLeft (s t : Finset (Fin d)) (row : Fin d) (hs : row ∉ s)
      (ht : row ∈ t) (hrest : (t.erase row).Nonempty) (hs' : s.Nonempty) :
      ColumnEdit [s, t] [insert row s, t.erase row]

def LocalEdit {d : ℕ} (x y : Alignment d) : Prop :=
  ∃ pre a b post, x = pre ++ a ++ post ∧ y = pre ++ b ++ post ∧ ColumnEdit a b

noncomputable def gibbsWeight {X : Type*} (cost : X → ℝ) (β : ℝ) (x : X) : ℝ :=
  Real.exp (-β * cost x)

noncomputable def gibbs {X : Type*} [Fintype X] (cost : X → ℝ) (β : ℝ)
    (x : X) : ℝ :=
  gibbsWeight cost β x / ∑ y, gibbsWeight cost β y

noncomputable def swapAccept (β γ x y : ℝ) : ℝ :=
  min 1 (Real.exp ((γ - β) * (y - x)))

noncomputable def swapMean {X : Type*} [Fintype X] (cost : X → ℝ) (β γ : ℝ) : ℝ :=
  ∑ x, ∑ y, gibbs cost β x * gibbs cost γ y * swapAccept β γ (cost x) (cost y)

noncomputable def twoLawTV {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, |p x * q y - q x * p y|

def greedyGrid (eligible : ℕ → ℕ → Prop) (endpoint : ℕ) : List ℕ → Prop
  | [] => False
  | [_] => True
  | i :: j :: rest =>
    i < j ∧ j ≤ endpoint ∧ eligible i j ∧
      (∀ k, j < k → k ≤ endpoint → ¬ eligible i k) ∧
      greedyGrid eligible endpoint (j :: rest)

def feasibleGrid (eligible : ℕ → ℕ → Prop) (endpoint : ℕ) : List ℕ → Prop
  | [] => False
  | [_] => True
  | i :: j :: rest =>
    i < j ∧ j ≤ endpoint ∧ eligible i j ∧ feasibleGrid eligible endpoint (j :: rest)

inductive Step where
  | h | v | d
  deriving DecidableEq, Fintype

inductive PairEdit : List Step → List Step → Prop where
  | splitH : PairEdit [.d] [.h, .v]
  | splitV : PairEdit [.d] [.v, .h]
  | mergeH : PairEdit [.h, .v] [.d]
  | mergeV : PairEdit [.v, .h] [.d]
  | moveH : PairEdit [.h, .d] [.d, .h]
  | moveHRev : PairEdit [.d, .h] [.h, .d]
  | moveV : PairEdit [.v, .d] [.d, .v]
  | moveVRev : PairEdit [.d, .v] [.v, .d]

def stepX : Step → ℕ
  | .h | .d => 1
  | .v => 0

def stepY : Step → ℕ
  | .v | .d => 1
  | .h => 0

def offsetX (p : List Step) : ℕ := (p.map stepX).sum
def offsetY (p : List Step) : ℕ := (p.map stepY).sum

noncomputable def boundedPaths : ℕ → Finset (List Step)
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun (a : Step) =>
      (boundedPaths n).image (List.cons a))

noncomputable def routes (n : ℕ) : Finset (List Step) :=
  (boundedPaths (6 * n)).filter fun p => offsetX p = 3 * n ∧ offsetY p = 3 * n

/-- Counts AA and WW on the specified words, from starting offsets i and j. -/
def registers (n i j : ℕ) : List Step → ℕ × ℕ
  | [] => (0, 0)
  | .h :: p => registers n (i + 1) j p
  | .v :: p => registers n i (j + 1) p
  | .d :: p =>
    let r := registers n (i + 1) (j + 1) p
    (r.1 + if n ≤ i ∧ j < 2*n then 1 else 0,
     r.2 + if i < n ∧ 2*n ≤ j then 1 else 0)

def aa (n : ℕ) (p : List Step) : ℕ := (registers n 0 0 p).1
def ww (n : ℕ) (p : List Step) : ℕ := (registers n 0 0 p).2

noncomputable def pamCost (n : ℕ) (p : List Step) : ℝ :=
  18 * (n : ℝ) - 8 * (aa n p : ℝ) - 23 * (ww n p : ℝ)

inductive GapRun where
  | none | hSingle | hLong | vSingle | vLong
  deriving DecidableEq

def closeRun (δ : ℤ) : GapRun → ℤ
  | .hSingle | .vSingle => δ
  | _ => 0

def nextRun : GapRun → Step → GapRun
  | _, .d => .none
  | .hSingle, .h | .hLong, .h => .hLong
  | .vSingle, .v | .vLong, .v => .vLong
  | _, .h => .hSingle
  | _, .v => .vSingle

def transitionWeight (sub : ℕ → ℕ → ℤ) (gap δ : ℤ)
    (i j : ℕ) (r : GapRun) (s : Step) : ℤ :=
  let linear := match s with
    | .d => sub i j
    | _ => gap
  let extend := match r, s with
    | .hSingle, .h | .hLong, .h | .vSingle, .v | .vLong, .v => true
    | _, _ => false
  linear + if extend then 0 else closeRun δ r

def pathCost (sub : ℕ → ℕ → ℤ) (gap δ : ℤ) (i j : ℕ) (r : GapRun) :
    List Step → ℤ
  | [] => closeRun δ r
  | s :: tail => transitionWeight sub gap δ i j r s +
      pathCost sub gap δ (i + stepX s) (j + stepY s) (nextRun r s) tail

noncomputable def suffixHistogram (sub : ℕ → ℕ → ℤ) (gap δ : ℤ)
    (i j n m : ℕ) (r : GapRun) (energy : ℤ) : ℕ :=
  ((boundedPaths (n + m)).filter fun path =>
    offsetX path = n ∧ offsetY path = m ∧ pathCost sub gap δ i j r path = energy).card

abbrev Route (n : ℕ) := ↥(routes n)

def PairNeighbor (x y : List Step) : Prop :=
  ∃ pre a b post, x = pre ++ a ++ post ∧ y = pre ++ b ++ post ∧ PairEdit a b

abbrev Kernel (X : Type*) := X → X → ℝ

def Markov {X : Type*} [Fintype X] (P : Kernel X) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

def Balanced {X : Type*} (π : X → ℝ) (P : Kernel X) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

noncomputable def advance {X : Type*} [Fintype X] (mass : X → ℝ) (P : Kernel X)
    (y : X) : ℝ :=
  ∑ x, mass x * P x y

end PolymerTempering
