module

public import Mathlib

open scoped BigOperators
open Classical

@[expose] public noncomputable section

namespace BHRate

abbrev State (q : ℕ) := Fin (q+1)
abbrev Vertex (n : ℕ) := Fin (n+1)
abbrev Table (q : ℕ) := Matrix (State q) (State q) ℝ

structure Edge (q : ℕ) where
  left : State q → ℝ
  right : State q → ℝ
  joint : Table q

def Edge.IsPositive {q : ℕ} (e : Edge q) : Prop :=
  (∀ a b, 0 < e.joint a b) ∧ (∀ a, 0 < e.left a) ∧ (∀ b, 0 < e.right b) ∧
  (∀ a, ∑ b, e.joint a b = e.left a) ∧
  (∀ b, ∑ a, e.joint a b = e.right b) ∧ (∑ a, e.left a) = 1

def Edge.flip {q : ℕ} (e : Edge q) : Edge q := ⟨e.right, e.left, e.joint.transpose⟩

def Edge.forward {q : ℕ} (e : Edge q) : Table q :=
  fun a b => e.joint a b / e.left a

def Edge.reverse {q : ℕ} (e : Edge q) : Table q := e.flip.forward

def Edge.effective {q : ℕ} (e : Edge q) (r : ℕ) : Table q :=
  (e.forward * e.reverse)^r * e.forward

def Edge.effectiveJoint {q : ℕ} (e : Edge q) (r : ℕ) : Table q :=
  Matrix.diagonal e.left * e.effective r

def Edge.standardized {q : ℕ} (e : Edge q) (j : Table q) : Table q :=
  fun a b => j a b / (Real.sqrt (e.left a) * Real.sqrt (e.right b))

def Edge.step {q : ℕ} (e : Edge q) (j : ℕ) : Table q :=
  if j % 2 = 0 then e.forward else e.reverse

def Edge.pathWeight {q k : ℕ} (e : Edge q) (x : Fin (k+1) → State q) : ℝ :=
  e.left (x 0) * ∏ j : Fin k, e.step j.val (x j.castSucc) (x j.succ)

def Edge.expectedChanges {q : ℕ} (e : Edge q) (k : ℕ) : ℝ :=
  ∑ x : Fin (k+1) → State q, e.pathWeight x *
    ((Finset.univ.filter (fun j : Fin k => x j.castSucc ≠ x j.succ)).card : ℝ)

def endpointRatio {q : ℕ} (rootPost transition : Table q) : Table q :=
  fun a b => rootPost a b / transition a b

def adjointCounts {q : ℕ} (pre step post g : Table q) : Table q :=
  fun a b => step a b * (pre.transpose * g * post.transpose) a b

structure TreeTables (n q : ℕ) where
  parent : Vertex n → Vertex n
  parentEarlier : ∀ v, v ≠ 0 → parent v < v
  mu : Vertex n → State q → ℝ
  joint : Vertex n → Table q

def TreeTables.edge {n q : ℕ} (T : TreeTables n q) (v : Vertex n) : Edge q :=
  ⟨T.mu (T.parent v), T.mu v, T.joint v⟩

def TreeTables.marginalLaw {n q : ℕ} (T : TreeTables n q) : Prop :=
  (∀ v a, 0 ≤ T.mu v a) ∧ (∀ v, (∑ a, T.mu v a) = 1) ∧
  ∀ v ≠ 0, (∀ a b, 0 ≤ T.joint v a b) ∧
    (∀ a, ∑ b, T.joint v a b = T.mu (T.parent v) a) ∧
    (∀ b, ∑ a, T.joint v a b = T.mu v b)

def TreeTables.assignment {n q : ℕ} (T : TreeTables n q)
    (x : Vertex n → State q) : TreeTables n q :=
  { T with
    mu := fun v a => if a = x v then 1 else 0
    joint := fun v a b => if a = x (T.parent v) ∧ b = x v then 1 else 0 }

def TreeTables.interpolate {n q : ℕ} (T U : TreeTables n q) (t : ℝ) : TreeTables n q :=
  { T with
    mu := fun v a => (1-t)*T.mu v a + t*U.mu v a
    joint := fun v a b => (1-t)*T.joint v a b + t*U.joint v a b }

def linearScore {n q : ℕ} (T : TreeTables n q)
    (g : Vertex n → State q → ℝ) (h : Vertex n → Table q) : ℝ :=
  (∑ v, ∑ a, g v a * T.mu v a) +
    ∑ v ∈ Finset.univ.erase 0, ∑ a, ∑ b, h v a b * T.joint v a b

def completeAux {n q : ℕ} (T : TreeTables n q)
    (root : State q → ℝ) (depart : Vertex n → State q → ℝ)
    (count : Vertex n → Table q) : ℝ :=
  (∑ v ∈ Finset.univ.erase 0, ∑ a, ∑ b, count v a b * Real.log (T.joint v a b)) +
    (∑ a, root a * Real.log (T.mu 0 a)) -
    (∑ v, ∑ a, depart v a * Real.log (T.mu v a))

end BHRate
