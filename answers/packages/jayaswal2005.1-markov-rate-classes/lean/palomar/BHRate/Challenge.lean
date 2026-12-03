import Mathlib

open scoped BigOperators
open Classical

noncomputable section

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


theorem effectiveMarginals_and_reverse {q : ℕ} (e : Edge q)
    (he : e.IsPositive) (r : ℕ) :
    (∀ a, ∑ b, e.effectiveJoint r a b = e.left a) ∧
    (∀ b, ∑ a, e.effectiveJoint r a b = e.right b) ∧
    e.flip.effectiveJoint r = (e.effectiveJoint r).transpose := by
  sorry

theorem effectiveJoint_zero {q : ℕ} (e : Edge q) (he : e.IsPositive) :
    e.effectiveJoint 0 = e.joint := by
  sorry

theorem standardized_odd_power {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    e.standardized (e.effectiveJoint r) =
      (e.standardized e.joint * (e.standardized e.joint).transpose)^r *
        e.standardized e.joint := by
  sorry

theorem expected_microchanges {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    e.expectedChanges (2*r+1) =
      ((2*r+1 : ℕ) : ℝ) * (1 - ∑ a, e.joint a a) := by
  sorry

theorem microstep_adjoint_entry {q : ℕ} (pre step post xi : Table q)
    (h : ∀ a b, 0 < (pre * step * post) a b) (x y : State q) :
    adjointCounts pre step post (endpointRatio xi (pre * step * post)) x y =
      ∑ a, ∑ b, xi a b * (pre a x * step x y * post y b) / (pre * step * post) a b := by
  sorry

theorem assignment_maximizes_linear_score {n q : ℕ} (T : TreeTables n q)
    (g : Vertex n → State q → ℝ) (h : Vertex n → Table q) :
    ∃ x : Vertex n → State q,
      ∀ U : TreeTables n q, U.parent = T.parent → U.marginalLaw →
        linearScore U g h ≤ linearScore (T.assignment x) g h := by
  sorry

theorem auxiliary_directional_derivative {n q : ℕ} (T U : TreeTables n q)
    (hmu : ∀ v a, 0 < T.mu v a) (hjoint : ∀ v a b, 0 < T.joint v a b)
    (root : State q → ℝ) (depart : Vertex n → State q → ℝ)
    (count : Vertex n → Table q) :
    let g := fun v a => ((if v = 0 then root a else 0) - depart v a) / T.mu v a
    let h := fun v a b => count v a b / T.joint v a b
    HasDerivAt (fun t : ℝ => completeAux (T.interpolate U t) root depart count)
      (linearScore U g h - linearScore T g h) 0 := by
  sorry

end BHRate
