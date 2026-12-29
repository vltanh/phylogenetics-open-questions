module

public import Mathlib

@[expose] public section

namespace RootDependence

noncomputable section

def metricInterval {α : Type} (distance : α → α → ℕ) (y z : α) : Set α :=
  {m | distance y m + distance m z = distance y z}

noncomputable def metricRootScore {α : Type} (distance : α → α → ℕ) (x y z : α) : ℕ :=
  distance y z + sInf {k | ∃ m ∈ metricInterval distance y z, k = distance x m}

noncomputable def metricTriple {α : Type} (distance : α → α → ℕ) (x y z : α) : ℕ :=
  sInf {k | ∃ m, k = distance x m + distance y m + distance z m}

inductive DNA where
  | A | C | G | T
  deriving DecidableEq

abbrev Symbol := Option DNA
abbrev Profile := List (Finset Symbol)
abbrev PairColumns := List (Finset Symbol × Finset Symbol)

def gapColumn : Finset Symbol := {none}

def singletonProfile (s : List DNA) : Profile :=
  s.map (fun x => {some x})

def validProfile (p : Profile) : Prop :=
  ∀ column ∈ p, column.Nonempty

inductive Represents : Profile → List DNA → Prop where
  | done : Represents [] []
  | skip {p : Profile} {s : List DNA} (column : Finset Symbol) :
      none ∈ column → Represents p s → Represents (column :: p) s
  | take {p : Profile} {s : List DNA} (column : Finset Symbol) (x : DNA) :
      some x ∈ column → Represents p s → Represents (column :: p) (x :: s)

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

noncomputable def profileCost (u v : Profile) : ℕ :=
  sInf {k | ∃ t, Trace u v t ∧ k = traceCost t}

noncomputable def wordEdit (x y : List DNA) : ℕ :=
  profileCost (singletonProfile x) (singletonProfile y)

def optimalTrace (u v : Profile) (cols : PairColumns) : Prop :=
  Trace u v cols ∧ traceCost cols = profileCost u v

noncomputable def rootScore (x y z : List DNA) : ℕ :=
  sInf {k | ∃ cols, optimalTrace (singletonProfile y) (singletonProfile z) cols ∧
    k = traceCost cols + profileCost (traceMedian cols) (singletonProfile x)}

noncomputable def exactTriple (x y z : List DNA) : ℕ :=
  sInf {k | ∃ m, k = wordEdit x m + wordEdit y m + wordEdit z m}

def sameTipDistance (x y z : List DNA) : Prop :=
  ∀ m ∈ metricInterval wordEdit y z, ∀ n ∈ metricInterval wordEdit y z,
    wordEdit x m = wordEdit x n

abbrev TripleColumns := List (Symbol × Symbol × Symbol)

def tripleRows (columns : TripleColumns) (x y z : List DNA) : Prop :=
  (columns.filterMap fun col => col.1) = x ∧
    (columns.filterMap fun col => col.2.1) = y ∧
    (columns.filterMap fun col => col.2.2) = z ∧
    ∀ col ∈ columns, col ≠ (none, none, none)

def cherryProjectionCost (columns : TripleColumns) : ℕ :=
  (columns.map fun col => if col.2.1 = col.2.2 then 0 else 1).sum

def extraProjectionCost (columns : TripleColumns) : ℕ :=
  (columns.map fun col => if col.1 = col.2.1 ∨ col.1 = col.2.2 then 0 else 1).sum

def uniqueLocalPaths (x y z : List DNA) : Prop :=
  ∃ cherry next, optimalTrace (singletonProfile y) (singletonProfile z) cherry ∧
    (∀ c, optimalTrace (singletonProfile y) (singletonProfile z) c → c = cherry) ∧
    optimalTrace (traceMedian cherry) (singletonProfile x) next ∧
    ∀ c, optimalTrace (traceMedian cherry) (singletonProfile x) c → c = next

def weightedScore (sub indel : ℕ) (cols : PairColumns) : ℕ :=
  (cols.map fun (u, v) =>
    if (u ∩ v).Nonempty then 0 else
    if u = gapColumn ∨ v = gapColumn then indel else sub).sum

def gapFree (p : Profile) : Prop :=
  ∀ col ∈ p, none ∉ col

end

end RootDependence
