import Mathlib

namespace RootDependenceChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

def metricInterval {α : Type} (distance : α → α → ℕ) (y z : α) : Set α :=
  {m | distance y m + distance m z = distance y z}

theorem endpoints_are_both_medians {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0) (y z : α) :
    y ∈ metricInterval distance y z ∧ z ∈ metricInterval distance y z := by
  sorry

theorem split_edge_preserves_minimum {α : Type} (distance : α → α → ℕ)
    (diagonal : ∀ x, distance x x = 0)
    (triangle : ∀ x y z, distance x z ≤ distance x y + distance y z) (x z : α) :
    IsLeast {k | ∃ y, k = distance x y + distance y z} (distance x z) := by
  sorry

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

def profileCost (u v : Profile) : ℕ :=
  sInf {k | ∃ t, Trace u v t ∧ k = traceCost t}

def wordEdit (x y : List DNA) : ℕ :=
  profileCost (singletonProfile x) (singletonProfile y)

def optimalTrace (u v : Profile) (cols : PairColumns) : Prop :=
  Trace u v cols ∧ traceCost cols = profileCost u v

theorem profile_distance (u v : Profile) (hu : validProfile u) (hv : validProfile v) :
    profileCost u v = sInf {k | ∃ x y, Represents u x ∧ Represents v y ∧ k = wordEdit x y} := by
  sorry

theorem interval_equals_all_median_words (y z m : List DNA) :
    m ∈ metricInterval wordEdit y z ↔
      ∃ cols, optimalTrace (singletonProfile y) (singletonProfile z) cols ∧
        Represents (traceMedian cols) m := by
  sorry

def rootScore (x y z : List DNA) : ℕ :=
  sInf {k | ∃ cols, optimalTrace (singletonProfile y) (singletonProfile z) cols ∧
    k = traceCost cols + profileCost (traceMedian cols) (singletonProfile x)}

def exactTriple (x y z : List DNA) : ℕ :=
  sInf {k | ∃ m, k = wordEdit x m + wordEdit y m + wordEdit z m}

theorem best_root_score_formula (x y z : List DNA) :
    rootScore x y z = wordEdit y z +
      sInf {k | ∃ m ∈ metricInterval wordEdit y z, k = wordEdit x m} := by
  sorry

theorem exact_at_root_iff (x y z : List DNA) :
    rootScore x y z = exactTriple x y z ↔
      ∃ m ∈ metricInterval wordEdit y z,
        wordEdit x m + wordEdit y m + wordEdit z m = exactTriple x y z := by
  sorry

def sameTipDistance (x y z : List DNA) : Prop :=
  ∀ m ∈ metricInterval wordEdit y z, ∀ n ∈ metricInterval wordEdit y z,
    wordEdit x m = wordEdit x n

theorem no_cost_variation_implies_invariance (x y z : List DNA)
    (hx : sameTipDistance x y z) (hy : sameTipDistance y x z)
    (hz : sameTipDistance z x y) :
    rootScore x y z = rootScore y x z ∧ rootScore x y z = rootScore z x y := by
  sorry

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

theorem triple_column_score (x y z : List DNA) :
    rootScore x y z = wordEdit y z +
      sInf {k | ∃ cols, tripleRows cols x y z ∧
        cherryProjectionCost cols = wordEdit y z ∧ k = extraProjectionCost cols} := by
  sorry

def uniqueLocalPaths (x y z : List DNA) : Prop :=
  ∃ cherry next, optimalTrace (singletonProfile y) (singletonProfile z) cherry ∧
    (∀ c, optimalTrace (singletonProfile y) (singletonProfile z) c → c = cherry) ∧
    optimalTrace (traceMedian cherry) (singletonProfile x) next ∧
    ∀ c, optimalTrace (traceMedian cherry) (singletonProfile x) c → c = next

open DNA in
theorem three_word_root_dependence :
    rootScore [A] [A,C,C] [G,G,A] = 5 ∧
    rootScore [A,C,C] [A] [G,G,A] = 4 ∧
    rootScore [G,G,A] [A] [A,C,C] = 4 ∧
    exactTriple [A] [A,C,C] [G,G,A] = 4 := by
  sorry

open DNA in
theorem unique_traces_counterexample :
    let x := [G,A,A,C,C]
    let y := [G,C,C,C,C,G,G,A]
    let z := [C,G,A,C,A,A,A]
    uniqueLocalPaths x y z ∧ uniqueLocalPaths y x z ∧ uniqueLocalPaths z x y ∧
      rootScore x y z = 9 ∧ rootScore y x z = 8 ∧ rootScore z x y = 8 := by
  sorry

def weightedScore (sub indel : ℕ) (cols : PairColumns) : ℕ :=
  (cols.map fun (u, v) =>
    if (u ∩ v).Nonempty then 0 else
    if u = gapColumn ∨ v = gapColumn then indel else sub).sum

def gapFree (p : Profile) : Prop :=
  ∀ col ∈ p, none ∉ col

theorem strict_gap_forces_diagonal (u v : Profile) (length sub indel : ℕ)
    (hu : u.length = length) (hv : v.length = length)
    (hu0 : gapFree u) (hv0 : gapFree v) (hu1 : validProfile u) (hv1 : validProfile v)
    (h : length * sub < 2 * indel) (cols : PairColumns)
    (hc : Trace u v cols)
    (hopt : ∀ other, Trace u v other → weightedScore sub indel cols ≤ weightedScore sub indel other) :
    cols = u.zip v ∧ gapFree (traceMedian cols) := by
  sorry

end

end RootDependenceChallenge
