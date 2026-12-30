module

public import Mathlib

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace KmerOverlap

abbrev Column (A I : Type) := I → A
abbrev Alignment (A I : Type) (m : ℕ) := Fin m → Column A I
abbrev Counts (A I : Type) (k : ℕ) := I → (Fin k → A) → ℕ

variable {A I : Type} {k m v : ℕ}

def wordCount [DecidableEq A] (row : List A) (word : Fin k → A) : ℕ :=
  ((List.range (row.length + 1 - k)).filter
    (fun j => (row.drop j).take k == List.ofFn word)).length

def listCounts [DecidableEq A] (k : ℕ) (columns : List (Column A I)) : Counts A I k :=
  fun row word => wordCount (columns.map (fun x => x row)) word

def wholeCounts [DecidableEq A] (k : ℕ) (x : Alignment A I m) : Counts A I k :=
  listCounts k (List.ofFn x)

abbrev FreeWord (A : Type) (a : A) (h : ℕ) :=
  {word : Fin (h + 1) → A // word (Fin.last h) ≠ a}

def retainedCount [DecidableEq A] (a : A) (h : ℕ)
    (columns : List (Column A I)) (j : I × FreeWord A a h) : ℕ :=
  listCounts (h + 1) columns j.1 j.2.1

def lastColumns (h : ℕ) (columns : List (Column A I)) : List (Column A I) :=
  columns.drop (columns.length - h)

noncomputable def PositiveLaw [Fintype A] [Fintype I] (p : Column A I → ℝ) : Prop := by
  classical
  exact (∀ x, 0 < p x) ∧ ∑ x, p x = 1

noncomputable def marginal [Fintype A] [Fintype I]
    (p : Column A I → ℝ) (row : I) (letter : A) : ℝ := by
  classical
  exact ∑ x, if x row = letter then p x else 0

noncomputable def countEventMass [Fintype A] [Fintype I]
    (p : Column A I → ℝ) (m k : ℕ) (event : Counts A I k → Prop) : ℝ := by
  classical
  exact ∑ x : Alignment A I m,
    if event (wholeCounts k x) then ∏ j : Fin m, p (x j) else 0

noncomputable def countTV [Fintype A] [Fintype I]
    (p q : Column A I → ℝ) (m k : ℕ) : ℝ := by
  classical
  exact 1 - ∑ c ∈ (Finset.univ : Finset (Alignment A I m)).image (wholeCounts k),
    min (countEventMass p m k (fun b => b = c))
        (countEventMass q m k (fun b => b = c))

noncomputable def expectedDecision [Fintype A] [Fintype I]
    (p : Column A I → ℝ) (m k : ℕ) (decideOne : Counts A I k → ℝ) : ℝ := by
  classical
  exact ∑ x : Alignment A I m,
    decideOne (wholeCounts k x) * (∏ j : Fin m, p (x j))

def CountContiguous [Fintype A] [Fintype I]
    (p q : Column A I → ℝ) (k : ℕ) : Prop :=
  ∀ E : ℕ → Counts A I k → Prop,
    (Tendsto (fun m => countEventMass p m k (E m)) atTop (𝓝 0) ↔
     Tendsto (fun m => countEventMass q m k (E m)) atTop (𝓝 0))

structure StationaryTree (A I : Type) [Fintype A] (v : ℕ) where
  parent : Fin v → Fin (v + 1)
  parentEarlier : ∀ e, (parent e).val < e.val + 1
  leaf : I → Fin (v + 1)
  leafInjective : Function.Injective leaf
  leafExactly : ∀ u, (∃ i, leaf i = u) ↔ ∀ e, parent e ≠ u
  transition : Fin v → A → A → ℝ
  transitionPositive : ∀ e a b, 0 < transition e a b
  transitionNormalized : ∀ e a, ∑ b, transition e a b = 1

noncomputable def treeColumnLaw [Fintype A] [Fintype I] (pi : A → ℝ)
    (tree : StationaryTree A I v) (x : Column A I) : ℝ := by
  classical
  exact ∑ assignment : Fin (v + 1) → A,
    if ∀ i, assignment (tree.leaf i) = x i then
      pi (assignment 0) * ∏ e : Fin v,
        tree.transition e (assignment (tree.parent e)) (assignment e.succ)
    else 0

def HasStationaryLaw [Fintype A] (pi : A → ℝ) (tree : StationaryTree A I v) : Prop :=
  ∀ e b, ∑ a, pi a * tree.transition e a b = pi b

noncomputable def jcTransition (time : ℝ) (a b : Fin 4) : ℝ :=
  (if a = b then Real.exp (-time) else 0) + (1 - Real.exp (-time)) / 4

end KmerOverlap
