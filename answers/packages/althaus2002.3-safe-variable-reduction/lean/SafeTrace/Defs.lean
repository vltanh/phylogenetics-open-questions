module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace SafeTrace

abbrev Index := ℕ × ℕ
abbrev Matches := List Index

inductive Label
  | aligned (i j : ℕ)
  | leftRun (lo hi : ℕ)
  | rightRun (lo hi : ℕ)
  deriving DecidableEq

inductive Mode
  | fresh
  | afterLeft
  | afterRight
  deriving DecidableEq

structure Node where
  i : ℕ
  j : ℕ
  mode : Mode
  deriving DecidableEq

def gapLabels (start : Index) (finish : Index) : List Label :=
  (if start.1 < finish.1 then [Label.leftRun (start.1 + 1) finish.1] else []) ++
  (if start.2 < finish.2 then [Label.rightRun (start.2 + 1) finish.2] else [])

def traceLabels (finish : Index) : Index → Matches → List Label
  | start, [] => gapLabels start finish
  | start, (i, j) :: tail =>
    gapLabels start (i - 1, j - 1) ++
      [Label.aligned i j] ++ traceLabels finish (i, j) tail

def inRectangle (start finish : Index) (pairs : Matches) : Prop :=
  (∀ p ∈ pairs, start.1 < p.1 ∧ start.2 < p.2 ∧ p.1 ≤ finish.1 ∧ p.2 ≤ finish.2) ∧
    pairs.Pairwise (fun a b => a.1 < b.1 ∧ a.2 < b.2)

def normalizedStep (v : Node) (next : Label) : Option Node :=
  match next with
  | .aligned i j =>
      if i = v.i + 1 ∧ j = v.j + 1 then some ⟨i, j, .fresh⟩ else none
  | .leftRun lo hi =>
      if lo = v.i + 1 ∧ lo ≤ hi ∧ v.mode = .fresh then some ⟨hi, v.j, .afterLeft⟩
      else none
  | .rightRun lo hi =>
      if lo = v.j + 1 ∧ lo ≤ hi ∧ v.mode ≠ .afterRight then some ⟨v.i, hi, .afterRight⟩
      else none

def labeledWalk (start : Node) (labels : List Label) : Option Node :=
  labels.foldl (fun current label => current.bind (fun node => normalizedStep node label)) (some start)

def pathBetween (start finish : Index) (labels : List Label) : Prop :=
  ∃ mode, labeledWalk ⟨start.1, start.2, .fresh⟩ labels = some ⟨finish.1, finish.2, mode⟩

def weight (cost : Label → ℝ) (labels : List Label) : ℝ :=
  (labels.map cost).sum

def traceScore (cost : Label → ℝ) (start finish : Index) (pairs : Matches) : ℝ :=
  weight cost (traceLabels finish start pairs)

def leftFragment (cut : Index) (pairs : Matches) : Matches :=
  pairs.filter (fun ij => decide (ij.1 ≤ cut.1 ∧ ij.2 ≤ cut.2))

def rightFragment (cut : Index) (pairs : Matches) : Matches :=
  pairs.filter (fun ij => decide (cut.1 < ij.1 ∧ cut.2 < ij.2))

noncomputable def premium (g : ℕ → ℕ → ℝ) (length cut : ℕ) : ℝ := by
  classical
  let pairs := (Finset.range (length + 1)).product (Finset.range (length + 1))
  let crossing := pairs.filter (fun lu => 0 < lu.1 ∧ lu.1 ≤ cut ∧ cut < lu.2)
  let increments := crossing.image (fun lu => g lu.1 lu.2 - g lu.1 cut - g (cut + 1) lu.2)
  exact (insert 0 increments).max' (by simp)

def leftCost (cost : Label → ℝ) : ℕ → ℕ → ℝ :=
  fun lo hi => cost (.leftRun lo hi)

def rightCost (cost : Label → ℝ) : ℕ → ℕ → ℝ :=
  fun lo hi => cost (.rightRun lo hi)

def cutCap (opt first last a b : ℝ) : ℝ :=
  min opt (first + last + a + b)

structure LP (V I J : Type*) where
  c : V → ℝ
  A : I → V → ℝ
  b : I → ℝ
  E : J → V → ℝ
  d : J → ℝ

def Feasible {V I J : Type*} [Fintype V] (lp : LP V I J) (x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
  (∀ i, ∑ v, lp.A i v * x v ≤ lp.b i) ∧
  (∀ j, ∑ v, lp.E j v * x v = lp.d j)

def objective {V I J : Type*} [Fintype V] (lp : LP V I J) (x : V → ℝ) : ℝ :=
  ∑ v, lp.c v * x v

def residual {V I J : Type*} [Fintype I] [Fintype J] (lp : LP V I J)
    (lam : I → ℝ) (nu : J → ℝ) (v : V) : ℝ :=
  lp.c v - (∑ i, lp.A i v * lam i) - (∑ j, lp.E j v * nu j)

def rowRhs {V I J : Type*} [Fintype I] [Fintype J] (lp : LP V I J)
    (lam : I → ℝ) (nu : J → ℝ) : ℝ :=
  (∑ i, lp.b i * lam i) + (∑ j, lp.d j * nu j)

noncomputable def boxBound {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (lp : LP V I J) (lam : I → ℝ) (nu : J → ℝ) : ℝ :=
  rowRhs lp lam nu + ∑ v, max 0 (residual lp lam nu v)

end SafeTrace
