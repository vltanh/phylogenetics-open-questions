import Mathlib

open scoped BigOperators

namespace ExactAlignmentChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev Row (α : Type) := List (Option α)
abbrev Matrix (n : ℕ) (α : Type) := List (Fin n → Option α)

def ungap {α : Type} (row : Row α) : List α := row.filterMap id

def rowAt {n : ℕ} {α : Type} (a : Matrix n α) (v : Fin n) : Row α :=
  a.map (fun col => col v)

-- Parents are given an earlier index, and index zero is the unique root.
structure ParentTree (n : ℕ) where
  parent : Fin n → Option (Fin n)
  parentEarlier : ∀ v u, parent v = some u → u.val < v.val
  rootUnique : ∀ v, parent v = none ↔ v.val = 0

def ParentTree.isTip {n : ℕ} (t : ParentTree n) (v : Fin n) : Prop :=
  ∀ u, t.parent u ≠ some v

def isEdgeAlignment {α : Type} (a b : List α) (cols : List (Option α × Option α)) : Prop :=
  ungap (cols.map Prod.fst) = a ∧ ungap (cols.map Prod.snd) = b ∧
    ∀ col ∈ cols, col ≠ (none, none)

def pairCost {α : Type} (c : Option α → Option α → ℝ)
    (a b : List α) : ℝ :=
  sInf {value | ∃ cols : List (Option α × Option α), isEdgeAlignment a b cols ∧
    value = (cols.map fun col => c col.1 col.2).sum}

def objective {n : ℕ} {α : Type} (t : ParentTree n) (c : Option α → Option α → ℝ)
    (vertex : Fin n → List α) : ℝ :=
  ∑ v : Fin n, (t.parent v).elim 0 (fun p => pairCost c (vertex p) (vertex v))

def exactCost {n : ℕ} {α : Type} (t : ParentTree n) (c : Option α → Option α → ℝ)
    (observed : Fin n → List α) : ℝ :=
  sInf {value | ∃ vertex : Fin n → List α, (∀ v, t.isTip v → vertex v = observed v) ∧
    value = objective t c vertex}

def matrixCost {n : ℕ} {α : Type} (t : ParentTree n) (c : Option α → Option α → ℝ)
    (a : Matrix n α) : ℝ :=
  (a.map fun col => ∑ v : Fin n, (t.parent v).elim 0 (fun p => c (col p) (col v))).sum

def staticCost {n : ℕ} {α : Type} (t : ParentTree n) (c : Option α → Option α → ℝ)
    (a : Matrix n α) : ℝ :=
  sInf {value | ∃ b : Matrix n α, b.length = a.length ∧
    (∀ v, t.isTip v → rowAt a v = rowAt b v) ∧ value = matrixCost t c b}

def leafMatrix {n : ℕ} {α : Type} (t : ParentTree n) (observed : Fin n → List α)
    (a : Matrix n α) : Prop :=
  (∀ v, t.isTip v → ungap (rowAt a v) = observed v) ∧
    ∀ col ∈ a, ∃ v, t.isTip v ∧ col v ≠ none

theorem exact_le_static {n : ℕ} {α : Type} [Fintype α] (t : ParentTree n)
    (c : Option α → Option α → ℝ) (observed : Fin n → List α) (a : Matrix n α)
    (hc : ∀ x y, 0 ≤ c x y) (hsym : ∀ x y, c x y = c y x)
    (hgap : c none none = 0) (ha : leafMatrix t observed a) :
    exactCost t c observed ≤ staticCost t c a := by
  sorry

theorem exact_equals_best_alignment {n : ℕ} {α : Type} [Fintype α] (t : ParentTree n)
    (c : Option α → Option α → ℝ) (observed : Fin n → List α)
    (hc : ∀ x y, 0 ≤ c x y) (hsym : ∀ x y, c x y = c y x) (hgap : c none none = 0) :
    ∃ a : Matrix n α, leafMatrix t observed a ∧
      exactCost t c observed = staticCost t c a ∧
      ∀ b, leafMatrix t observed b → staticCost t c a ≤ staticCost t c b := by
  sorry

inductive DNA where
  | A | C | G | T
  deriving DecidableEq

abbrev Symbol := Option DNA
abbrev Profile := List (Finset Symbol)
abbrev PairColumns := List (Finset Symbol × Finset Symbol)

def gapColumn : Finset Symbol := {none}

def columnMerge (u v : Finset Symbol) : ℕ × Finset Symbol :=
  if (u ∩ v).Nonempty then (0, u ∩ v) else (1, u ∪ v)

def traceCost (cols : PairColumns) : ℕ :=
  (cols.map fun col => (columnMerge col.1 col.2).1).sum

def traceMedian (cols : PairColumns) : Profile :=
  (cols.map fun col => (columnMerge col.1 col.2).2).filter (fun x => decide (x ≠ gapColumn))

inductive Trace : Profile → Profile → PairColumns → Prop where
  | done : Trace [] [] []
  | left {us vs : Profile} {cols : PairColumns} (u : Finset Symbol) :
      Trace us vs cols → Trace (u :: us) vs ((u, gapColumn) :: cols)
  | right {us vs : Profile} {cols : PairColumns} (v : Finset Symbol) :
      Trace us vs cols → Trace us (v :: vs) ((gapColumn, v) :: cols)
  | both {us vs : Profile} {cols : PairColumns} (u v : Finset Symbol) :
      Trace us vs cols → Trace (u :: us) (v :: vs) ((u, v) :: cols)

def optimalTrace (u v : Profile) (cols : PairColumns) : Prop :=
  Trace u v cols ∧ ∀ other, Trace u v other → traceCost cols ≤ traceCost other

inductive TaxonTree (n : ℕ) where
  | tip (v : Fin n)
  | fork (left right : TaxonTree n)

def tipLabels {n : ℕ} : TaxonTree n → List (Fin n)
  | .tip v => [v]
  | .fork l r => tipLabels l ++ tipLabels r

def usesAllLabels {n : ℕ} (t : TaxonTree n) : Prop :=
  (tipLabels t).Nodup ∧ (tipLabels t).toFinset = Finset.univ

def singletonProfile (s : List DNA) : Profile := s.map fun x => {some x}

inductive DownPass {n : ℕ} (s : Fin n → List DNA) :
    TaxonTree n → Profile → ℕ → Prop where
  | tip (v : Fin n) : DownPass s (.tip v) (singletonProfile (s v)) 0
  | fork {l r : TaxonTree n} {u v : Profile} {x y : ℕ} {cols : PairColumns} :
      DownPass s l u x → DownPass s r v y → optimalTrace u v cols →
      DownPass s (.fork l r) (traceMedian cols) (x + y + traceCost cols)

open DNA in
def sequences4 : Fin 4 → List DNA :=
  ![[A,A,C,C,C,G,T,T,A,T,G,G,C,C,A],
    [A,G,T,T,C,C,A,T,G,G,A,A,C,C,C],
    [C,C,A,G,T,T,A,A,C,C,C,T,G,G,A],
    [G,A,C,C,C,G,T,T,A,T,G,G,C,C,A]]

def sequences3 (v : Fin 3) : List DNA :=
  sequences4 ⟨v.val, Nat.lt_trans v.isLt (by decide : 3 < 4)⟩

def validMSA {n : ℕ} (s : Fin n → List DNA) (a : Matrix n DNA) : Prop :=
  (∀ v, ungap (rowAt a v) = s v) ∧ ∀ col ∈ a, ∃ v, col v ≠ none

def sumOfPairs {n : ℕ} (a : Matrix n DNA) : ℕ :=
  (a.map fun col => ∑ i : Fin n, ∑ j : Fin n,
    if i < j ∧ col i ≠ col j then 1 else 0).sum

def fitch {n : ℕ} (col : Fin n → Symbol) : TaxonTree n → ℕ × Finset Symbol
  | .tip v => (0, {col v})
  | .fork l r =>
    let (lc, ls) := fitch col l
    let (rc, rs) := fitch col r
    let (cost, states) := columnMerge ls rs
    (lc + rc + cost, states)

def staticScore {n : ℕ} (t : TaxonTree n) (a : Matrix n DNA) : ℕ :=
  (a.map fun col => (fitch col t).1).sum

def root3 : TaxonTree 3 := .fork (.tip 0) (.fork (.tip 1) (.tip 2))

def bestQuartet : TaxonTree 4 := .fork (.fork (.tip 0) (.tip 3)) (.fork (.tip 1) (.tip 2))

theorem three_tip_downpass (t : TaxonTree 3) (ht : usesAllLabels t) :
    (∃ p, DownPass sequences3 t p 16) ∧
      ∀ p k, DownPass sequences3 t p k → k = 16 := by
  sorry

theorem three_tip_static :
    ∃ a : Matrix 3 DNA, validMSA sequences3 a ∧ sumOfPairs a = 30 ∧
      staticScore root3 a = 15 ∧
      ∀ b, validMSA sequences3 b →
        30 ≤ sumOfPairs b ∧ (sumOfPairs b = 30 → b = a) ∧ 15 ≤ staticScore root3 b := by
  sorry

theorem four_tip_downpass :
    (∃ t p, usesAllLabels t ∧ DownPass sequences4 t p 17) ∧
      ∀ t p k, usesAllLabels t → DownPass sequences4 t p k → 17 ≤ k := by
  sorry

theorem four_tip_static :
    ∃ a : Matrix 4 DNA, validMSA sequences4 a ∧ sumOfPairs a = 51 ∧
      staticScore bestQuartet a = 16 ∧
      (∀ b, validMSA sequences4 b → 51 ≤ sumOfPairs b) ∧
      ∀ t b, usesAllLabels t → validMSA sequences4 b → 16 ≤ staticScore t b := by
  sorry

end

end ExactAlignmentChallenge
