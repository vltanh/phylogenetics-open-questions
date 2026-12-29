module

public import AnchoredCycle.Defs

@[expose] public section

namespace AnchoredCycle.Opt

open scoped List
variable {α : Type*}

def Proper (F : Finset (Triple α)) : Prop :=
  ∀ t ∈ F, t.left ≠ t.middle ∧ t.middle ≠ t.right

def Past (l : List α) (a b c : α) : Prop :=
  [a,b,c] <+ l ∨ [a,b] <+ l ∧ c ∉ l

def paid (l : List α) (t : Triple α) : Prop :=
  Past l t.left t.middle t.right ∨ Past l t.right t.middle t.left

noncomputable def credit (F : Finset (Triple α)) (w : Triple α → ℚ) (l : List α) : ℚ := by
  classical
  exact F.sum fun t => if paid l t then w t else 0

variable [DecidableEq α]

def earn (P : Finset α) (v : α) (t : Triple α) : Prop :=
  t.middle = v ∧ ((t.left ∈ P ∧ t.right ∉ P) ∨ (t.right ∈ P ∧ t.left ∉ P))

instance (P : Finset α) (v : α) (t : Triple α) : Decidable (earn P v t) := by
  unfold earn
  infer_instance

def gain (F : Finset (Triple α)) (w : Triple α → ℚ) (P : Finset α) (v : α) : ℚ :=
  F.sum fun t => if earn P v t then w t else 0

def best : List (List α × ℚ) → List α × ℚ
  | [] => ([],0)
  | h :: t =>
    let b := best t
    if t.isEmpty || b.2 ≤ h.2 then h else b

def extend (F : Finset (Triple α)) (w : Triple α → ℚ) (U : Finset α)
    (p : List α × ℚ) (v : α) : List α × ℚ :=
  (p.1 ++ [v], p.2 + gain F w (U.erase v) v)

/-- Evaluate the subset recurrence using a covering list of last elements. -/
def solve (F : Finset (Triple α)) (w : Triple α → ℚ) (order : List α) :
    ℕ → Finset α → List α × ℚ
  | 0, _ => ([],0)
  | m+1, U => best ((order.filter fun v => v ∈ U).map fun v =>
      extend F w U (solve F w order m (U.erase v)) v)

def Permutes (U : Finset α) (l : List α) : Prop := l.Nodup ∧ l.toFinset = U

def Optimal (F : Finset (Triple α)) (w : Triple α → ℚ) (U : Finset α)
    (p : List α × ℚ) : Prop :=
  Permutes U p.1 ∧ p.2 = credit F w p.1 ∧ ∀ l, Permutes U l → credit F w l ≤ p.2

end AnchoredCycle.Opt
