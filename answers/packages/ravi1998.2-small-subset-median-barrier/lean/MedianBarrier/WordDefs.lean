module

public import MedianBarrier.SharpDefs
public import Mathlib.Order.Lattice.Nat

@[expose] public section
namespace MedianBarrier

noncomputable section

open Finset

def wordScore {α : Type*} (d : Option α → Option α → ℕ)
    (r : List (Column α)) : ℕ := (r.map (fun c => d c.1 c.2)).sum

def wordMetric {α : Type*} (d : Option α → Option α → ℕ)
    (w v : List α) : ℕ :=
  sInf {m | ∃ r, leftWord r = w ∧ rightWord r = v ∧ wordScore d r = m}

inductive MedianHull {α : Type*} {n : ℕ} (d : α → α → ℕ) (l : Fin n → α)
    (p : ℕ) : α → Prop
  | seed {x} : AllMedians d l p x → MedianHull d l p x
  | step {k : ℕ} (hk : 0 < k) (hle : k ≤ p) (s : Fin k → α)
      (prior : ∀ i, MedianHull d l p (s i))
      (x : α) (h : ∀ y, metricStarCost d s x ≤ metricStarCost d s y) : MedianHull d l p x

def sharpLeaves (n p : ℕ) (i : Fin n) : List (Letter n p) := [.leaf i]

end

end MedianBarrier
