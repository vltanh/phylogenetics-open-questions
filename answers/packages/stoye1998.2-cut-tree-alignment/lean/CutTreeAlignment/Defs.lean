module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace CutTreeAlignment

abbrev Rows (k : ℕ) (A : Type*) := Fin k → List A
abbrev Column (k : ℕ) (A : Type*) := Fin k → Option A
abbrev Alignment (k : ℕ) (A : Type*) := List (Column k A)

structure LeafGraph (k : ℕ) (V : Type*) where
  leaf : Fin k ↪ V
  edges : Finset (V × V)

structure SymbolMetric (A : Type*) where
  d : Option A → Option A → ℕ
  zero_iff : ∀ a b, d a b = 0 ↔ a = b
  symm : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a c ≤ d a b + d b c

def edgeSum {k : ℕ} {A V : Type*} (T : LeafGraph k V) (metric : SymbolMetric A)
    (label : V → Option A) : ℕ :=
  ∑ e ∈ T.edges, metric.d (label e.1) (label e.2)

noncomputable def columnCost {k : ℕ} {A V : Type*} (T : LeafGraph k V)
    (metric : SymbolMetric A) (y : Column k A) : ℕ :=
  sInf {n | ∃ label : V → Option A,
    (∀ i, label (T.leaf i) = y i) ∧ n = edgeSum T metric label}

def projected {k : ℕ} {A : Type*} (columns : Alignment k A) (i : Fin k) : List A :=
  columns.filterMap (fun col => col i)

def Aligns {k : ℕ} {A : Type*} (rows : Rows k A) (columns : Alignment k A) : Prop :=
  (∀ col ∈ columns, ∃ i, (col i).isSome = true) ∧ ∀ i, projected columns i = rows i

noncomputable def score {k : ℕ} {A V : Type*} (T : LeafGraph k V) (metric : SymbolMetric A)
    (columns : Alignment k A) : ℕ :=
  (columns.map (columnCost T metric)).sum

noncomputable def optimum {k : ℕ} {A V : Type*} (T : LeafGraph k V) (metric : SymbolMetric A)
    (rows : Rows k A) : ℕ :=
  sInf {n | ∃ cols, Aligns rows cols ∧ n = score T metric cols}

def CutAligns {q k : ℕ} {A : Type*} (blocks : Fin q → Rows k A)
    (columns : Alignment k A) : Prop :=
  ∃ perBlock : Fin q → Alignment k A,
    columns = (List.ofFn perBlock).flatten ∧ ∀ b, Aligns (blocks b) (perBlock b)

noncomputable def cutOptimum {q k : ℕ} {A V : Type*} (T : LeafGraph k V)
    (metric : SymbolMetric A) (blocks : Fin q → Rows k A) : ℕ :=
  sInf {n | ∃ cols, CutAligns blocks cols ∧ n = score T metric cols}

def rowPrefix {k : ℕ} {A : Type*} (rows : Rows k A) (p : Fin k → ℕ) : Rows k A :=
  fun i => (rows i).take (p i)

def suffix {k : ℕ} {A : Type*} (rows : Rows k A) (p : Fin k → ℕ) : Rows k A :=
  fun i => (rows i).drop (p i)

def residues {k : ℕ} {A : Type*} (rows : Rows k A) : ℕ :=
  ∑ i, (rows i).length

def consumes {k : ℕ} (p : Fin k → ℕ) (U : Finset (Fin k)) : Prop :=
  U.Nonempty ∧ ∀ i ∈ U, 0 < p i

def previous {k : ℕ} (p : Fin k → ℕ) (U : Finset (Fin k)) : Fin k → ℕ :=
  fun i => p i - if i ∈ U then 1 else 0

def lastColumn {k : ℕ} {A : Type*} (rows : Rows k A) (p : Fin k → ℕ)
    (U : Finset (Fin k)) : Column k A :=
  fun i => if i ∈ U then (rows i)[p i - 1]? else none

def PathUses {V : Type*} (vertices : List V) (edge : V × V) : Prop :=
  ∃ u v, (u, v) ∈ vertices.zip vertices.tail ∧ (edge = (u, v) ∨ edge = (v, u))

def IsPath {k : ℕ} {V : Type*} (T : LeafGraph k V) (vertices : List V)
    (u v : V) : Prop :=
  vertices.head? = some u ∧ vertices.getLast? = some v ∧ vertices.Nodup ∧
    ∀ x y, (x, y) ∈ vertices.zip vertices.tail → (x, y) ∈ T.edges ∨ (y, x) ∈ T.edges

def asPair {k : ℕ} {A : Type*} (rows : Rows k A) (i j : Fin k) : Rows 2 A :=
  fun r => if r = 0 then rows i else rows j

def pairGraph : LeafGraph 2 (Fin 2) where
  leaf := Function.Embedding.refl (Fin 2)
  edges := {(0, 1)}

noncomputable def pairDistance {A : Type*} (metric : SymbolMetric A) (s t : List A) : ℕ :=
  optimum pairGraph metric (fun r => if r = 0 then s else t)

noncomputable def edgePairs {k : ℕ} {V : Type*}
    (pairs : Finset (Fin k × Fin k)) (path : Fin k × Fin k → List V) (e : V × V) :
    Finset (Fin k × Fin k) := by
  classical
  exact pairs.filter (fun p => PathUses (path p) e)

noncomputable def cutExcess {k : ℕ} {A : Type*} (metric : SymbolMetric A)
    (rows : Rows k A) (cut : Fin k → ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
    (pairDistance metric (rowPrefix rows cut p.1) (rowPrefix rows cut p.2) +
      pairDistance metric (suffix rows cut p.1) (suffix rows cut p.2) -
      pairDistance metric (rows p.1) (rows p.2))

def IsSplit {k : ℕ} {A : Type*} (metric : SymbolMetric A) (B : ℕ)
    (rows : Rows k A) (cut : Fin k → ℕ) : Prop :=
  ∃ i, B < (rows i).length ∧
    (∀ j, (rows j).length ≤ (rows i).length) ∧
    cut i = (rows i).length / 2 ∧
    (∀ j, cut j ≤ (rows j).length) ∧
    ∀ other : Fin k → ℕ, other i = cut i → (∀ j, other j ≤ (rows j).length) →
      cutExcess metric rows cut ≤ cutExcess metric rows other

inductive DcaPlan {k : ℕ} {A : Type*} (metric : SymbolMetric A) (B : ℕ) :
    Rows k A → List (Rows k A) → Prop
  | stop (rows : Rows k A) (small : ∀ i, (rows i).length ≤ B) :
      DcaPlan metric B rows [rows]
  | split (rows : Rows k A) (cut : Fin k → ℕ)
      (left right : List (Rows k A)) (chosen : IsSplit metric B rows cut)
      (lp : DcaPlan metric B (rowPrefix rows cut) left)
      (rp : DcaPlan metric B (suffix rows cut) right) :
      DcaPlan metric B rows (left ++ right)

def IsDescentWalk {I : Type*} (value : I → ℕ) (neighbor : I → I → Prop)
    (start : I) (moves : List I) : Prop :=
  ∀ x y, (x, y) ∈ (start :: moves).zip moves → neighbor x y ∧ value y < value x

inductive Toy where
  | a | b
  deriving DecidableEq, Fintype

open Toy

def toyMetric : SymbolMetric Toy where
  d x y := if x = y then 0 else 1
  zero_iff := by
    intro a b
    by_cases h : a = b <;> simp [h]
  symm := by
    intro a b
    by_cases h : a = b
    · simp [h]
    · have hr : b ≠ a := Ne.symm h
      simp [h, hr]
  triangle := by
    intro a b c
    by_cases hab : a = b
    · simp [hab]
    · by_cases hbc : b = c
      · simp [hbc]
      · by_cases hac : a = c <;> simp [hab, hbc, hac]

def toyRows : Rows 4 Toy := ![[a, b, a], [b, a, a], [a, b, a], [b, a, b]]

def toyBlocks : Fin 3 → Rows 4 Toy :=
  ![![[a], [], [a], []], ![[b], [b], [b], [b]], ![[a], [a, a], [a], [a, b]]]

def toyTree : LeafGraph 4 (Fin 6) where
  leaf := ⟨fun i => ⟨i.val, by have h := i.isLt; omega⟩, by
    intro i j h
    exact Fin.ext (congrArg (Fin.val (n := 6)) h)⟩
  edges := {(0, 4), (1, 4), (2, 5), (3, 5), (4, 5)}

def toyMoved : LeafGraph 4 (Fin 6) where
  leaf := toyTree.leaf
  edges := {(0, 5), (1, 4), (2, 5), (3, 4), (4, 5)}

def toyStartAlignment : Alignment 4 Toy :=
  [![some a, none, some a, none], ![some b, some b, some b, some b],
   ![some a, some a, some a, some a], ![none, some a, none, some b]]

def toyMovedAlignment : Alignment 4 Toy :=
  [![some a, none, some a, none], ![some b, some b, some b, some b],
   ![none, some a, none, some a], ![some a, some a, some a, some b]]

end CutTreeAlignment
