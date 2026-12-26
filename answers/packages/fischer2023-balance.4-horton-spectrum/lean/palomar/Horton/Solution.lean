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


private theorem order_pos (t : Tree) : 1 ≤ order t := by
  induction t with
  | leaf => decide
  | fork l r hl _ =>
    exact hl.trans ((le_max_left (order l) (order r)).trans (Nat.le_add_right ..))

/-- A stream of order `j` requires at least `2^(j-1)` leaves. -/
theorem orderBound (t : Tree) : 2 ^ (order t - 1) ≤ leaves t := by
  induction t with
  | leaf => decide
  | fork l r hl hr =>
    by_cases h : order l = order r
    · change 2 ^ ((max (order l) (order r) + (if order l = order r then 1 else 0)) - 1) ≤ leaves l + leaves r
      rw [if_pos h, max_eq_left (Nat.le_of_eq h.symm)]
      have hpos := order_pos l
      have hexp : order l + 1 - 1 = (order l - 1) + 1 := by omega
      rw [hexp, Nat.pow_succ]
      rw [← h] at hr
      omega
    · change 2 ^ ((max (order l) (order r) + (if order l = order r then 1 else 0)) - 1) ≤ leaves l + leaves r
      rw [ite_eq_right h, Nat.add_zero]
      rcases le_total (order l) (order r) with hle | hle
      · rw [max_eq_right hle]
        omega
      · rw [max_eq_left hle]
        omega

/-- Neither sign of the leaf-to-cherry ratio is a binary balance index. -/
theorem cherryRatioFails :
    ¬ Balance (fun t => (leaves t : ℝ) / b 2 t) ∧
    ¬ Balance (fun t => -(leaves t : ℝ) / b 2 t) := by
  constructor
  · intro h
    have hmin := (h.1 (perfect 2)).1
    change (4 : ℝ) / (↑(1 : ℕ)) ≤ (4 : ℝ) / (↑(2 : ℕ)) at hmin
    norm_num at hmin
  · intro h
    let c := perfect 1
    let t := Tree.fork c (.fork c (.fork c c))
    have ht : leaves t = 2 ^ 3 := by decide
    have htie : -(leaves t : ℝ) / b 2 t = -(leaves (perfect 3) : ℝ) / b 2 (perfect 3) := by
      change -(↑(8 : ℕ) : ℝ) / (↑(4 : ℕ)) = -(↑(8 : ℕ) : ℝ) / (↑(4 : ℕ))
      rfl
    have hneq : t ≠ perfect 3 := by decide
    exact hneq ((h.2 3 t ht).2.mp htie)

end Horton
