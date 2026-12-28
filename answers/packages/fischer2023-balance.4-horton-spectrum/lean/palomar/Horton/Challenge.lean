module
public import Mathlib
public noncomputable section

namespace Horton

inductive Tree where
  | leaf
  | fork (l r : Tree)
  deriving DecidableEq

def leaves (t : Tree) : ℕ :=
  Tree.rec 1 (fun _ _ l r => l + r) t

def order (t : Tree) : ℕ :=
  Tree.rec 1 (fun _ _ l r => max l r + if l = r then 1 else 0) t

def b (j : ℕ) (t : Tree) : ℕ :=
  Tree.rec (if j = 1 then 1 else 0)
    (fun l r bl br => bl + br + if order l = order r ∧ j = order l + 1 then 1 else 0) t

def Comb (t : Tree) : Prop :=
  Tree.rec True (fun l r cl cr => (l = .leaf ∧ cr) ∨ (r = .leaf ∧ cl)) t

def perfect (h : ℕ) : Tree :=
  Nat.rec .leaf (fun _ subtree => .fork subtree subtree) h

def comb (n : ℕ) : Tree :=
  Nat.rec .leaf (fun m subtree => if m = 0 then .leaf else .fork .leaf subtree) n

def Balance (f : Tree → ℝ) :=
  (∀ t, f (comb (leaves t)) ≤ f t ∧ (f (comb (leaves t))=f t ↔ Comb t)) ∧
  (∀ h t, leaves t=2^h → f t ≤ f (perfect h) ∧ (f t=f (perfect h) ↔ t=perfect h))


theorem orderBound (t : Tree) : 2 ^ (order t - 1) ≤ leaves t := by
  sorry

theorem cherryRatioFails :
    ¬ Balance (fun t => (leaves t : ℝ) / b 2 t) ∧
    ¬ Balance (fun t => -(leaves t : ℝ) / b 2 t) := by
  sorry

end Horton
