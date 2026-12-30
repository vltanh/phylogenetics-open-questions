module

public import GreedyTrace.Defs

@[expose] public section
namespace GreedyTrace

noncomputable section

open Finset

def side (right : Bool) (R : Finset ℕ) : Finset ℕ :=
  if right then late R else early R

def pairValue (n : ℕ) (R : Finset ℕ) : ℤ := (n : ℤ) * R.card.choose 2

def jointValue (n : ℕ) (right : Bool) (R : Finset ℕ) : ℤ :=
  pairValue n R + ∑ i ∈ side right R, matchWeight n i

def bestJoint (n : ℕ) (R : Finset ℕ) : ℤ :=
  max (jointValue n false R) (jointValue n true R)

def oppositeAlignment (n : ℕ) : Alignment n where
  singletonColumn := fun _ => 1
  yColumn := fun i => i.val
  yOrder := by decide

/- Both ends of Y remain. The boolean selects the character to expose. -/
def endLoss (n : ℕ) (R : Finset ℕ) (right : Bool) (c : Column) : ℤ :=
  (n : ℤ) * (c.nodes.card : ℤ) * ((R.card : ℤ) - c.nodes.card) +
  ∑ i ∈ (if c.takeY then ((side right R \ c.nodes) ∪ side (!right) c.nodes)
           else c.nodes), matchWeight n i

def EndMinimum (n : ℕ) (R : Finset ℕ) (right : Bool) (c : Column) : Prop :=
  Valid ⟨R, 0⟩ c ∧
    ∀ d, Valid ⟨R, 0⟩ d → endLoss n R right c ≤ endLoss n R right d

/- One Y character remains. The boolean identifies it by position in Y. -/
def lastLoss (n : ℕ) (R : Finset ℕ) (right : Bool) (c : Column) : ℤ :=
  (n : ℤ) * (c.nodes.card : ℤ) * ((R.card : ℤ) - c.nodes.card) +
  ∑ i ∈ (if c.takeY then side right R \ c.nodes else side right c.nodes), matchWeight n i

def LastMinimum (n : ℕ) (R : Finset ℕ) (right : Bool) (c : Column) : Prop :=
  Valid ⟨R, 1⟩ c ∧
    ∀ d, Valid ⟨R, 1⟩ d → lastLoss n R right c ≤ lastLoss n R right d

inductive LastRun (n : ℕ) (right : Bool) : Finset ℕ → ℤ → Prop
  | omit (R C : Finset ℕ) (q : ℤ) (hm : LastMinimum n R right ⟨C, false⟩)
      (tail : LastRun n right (R \ C) q) : LastRun n right R (pairValue n C + q)
  | take (R C : Finset ℕ) (q : ℤ) (hm : LastMinimum n R right ⟨C, true⟩)
      (tail : Run n ⟨R \ C, 2⟩ q) : LastRun n right R (jointValue n right C + q)

inductive EndRun (n : ℕ) : Finset ℕ → ℤ → Prop
  | omit (R C : Finset ℕ) (right : Bool) (q : ℤ) (hm : EndMinimum n R right ⟨C, false⟩)
      (tail : EndRun n (R \ C) q) : EndRun n R (pairValue n C + q)
  | take (R C : Finset ℕ) (right : Bool) (q : ℤ) (hm : EndMinimum n R right ⟨C, true⟩)
      (tail : LastRun n (!right) (R \ C) q) : EndRun n R (jointValue n right C + q)

def bestValue (n r : ℕ) : ℤ :=
  let h : ℤ := ((r + 1) / 2 : ℕ)
  (n : ℤ) * r.choose 2 + h * (4 * n + 1 - h)

def greedyAlignment (n : ℕ) : Alignment n where
  singletonColumn := fun i => if i.val < n-5 then i.val else n-5 + i.val % 2
  yColumn := fun j => n-5 + j.val
  yOrder := by simp

def exposed (R : Finset ℕ) (v : Option ℕ) : Prop :=
  match v with
  | none => True
  | some i => i ∈ R

def frontierEdge (right : Bool) : Option ℕ → Option ℕ → Prop
  | some i, some j => i ≠ j
  | some i, none | none, some i => i % 2 = right.toNat
  | none, none => False

def hasCentre (right : Bool) (R : Finset ℕ) : Prop :=
  ∃ i ∈ R, ∀ v, exposed R v → v = some i ∨ frontierEdge right (some i) v

end

end GreedyTrace
