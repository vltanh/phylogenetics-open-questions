module
public import Mathlib
@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SiteConsistency

/- An arm lists attached subtrees from the top of the gall toward the reticulation. -/
mutual
  inductive Net (α : Type) where
    | tip (x : α)
    | fork (l r : Net α)
    | gall (l r : Arm α) (bottom : Net α)
  inductive Arm (α : Type) where
    | nil
    | cons (sub : Net α) (rest : Arm α)
end

mutual
  def Net.order {α : Type} : Net α → List α
    | .tip i => [i]
    | .fork l r => l.order ++ r.order
    | .gall l r b => l.down ++ b.order ++ r.up
  def Arm.down {α : Type} : Arm α → List α
    | .nil => []
    | .cons t a => t.order ++ a.down
  def Arm.up {α : Type} : Arm α → List α
    | .nil => []
    | .cons t a => a.up ++ t.order
end

inductive Tail {α : Type} : Arm α → Arm α → Prop where
  | here (a) : Tail a a
  | later {a b : Arm α} (t : Net α) : Tail a b → Tail (.cons t a) b

/- A gain lies in a subtree, below a fork, or along one arm. Its transmission
through the reticulation determines whether the bottom subtree is included. -/
mutual
  inductive Gain {α : Type} : Net α → List α → Prop where
    | empty (n) : Gain n []
    | full (n) : Gain n n.order
    | left {l s} (r) : Gain l s → Gain (.fork l r) s
    | right {r s} (l) : Gain r s → Gain (.fork l r) s
    | bottom {b s} (l r) : Gain b s → Gain (.gall l r b) s
    | inLeft {l s} (r b) : ArmGain l s → Gain (.gall l r b) s
    | inRight {r s} (l b) : ArmGain r s → Gain (.gall l r b) s
    | leftTail {l a} (r b) (keep : Bool) : Tail l a →
        Gain (.gall l r b) (a.down ++ (if keep then b.order else []))
    | rightTail {r a} (l b) (keep : Bool) : Tail r a →
        Gain (.gall l r b) ((if keep then b.order else []) ++ a.up)
  inductive ArmGain {α : Type} : Arm α → List α → Prop where
    | front {t s} (a) : Gain t s → ArmGain (.cons t a) s
    | later {a s} (t) : ArmGain a s → ArmGain (.cons t a) s
end

def contiguous {α : Type} (s word : List α) :=
  ∃ pre post : List α, word = pre ++ s ++ post

abbrev Span := ℕ × ℕ
def valid (e : Span) := e.1 ≤ e.2
def compat (e f : Span) : Prop :=
  e.2 < f.1 ∨ f.2 < e.1 ∨ (e.1 ≤ f.1 ∧ f.2 ≤ e.2) ∨ (f.1 ≤ e.1 ∧ e.2 ≤ f.2)
def laminar (h : Finset Span) : Prop := ∀ e ∈ h, ∀ f ∈ h, compat e f

def available (blocks : Finset Span) (a b : ℕ) :=
  blocks.filter fun e => a ≤ e.1 ∧ e.2 ≤ b

def feasible (blocks : Finset Span) (a b : ℕ) : Finset (Finset Span) := by
  classical
  exact (available blocks a b).powerset.filter laminar

def score (w : Span → ℕ) (h : Finset Span) := h.sum w
def optimum (blocks : Finset Span) (w : Span → ℕ) (a b : ℕ) :=
  (feasible blocks a b).sup (score w)

def bestSets (blocks : Finset Span) (w : Span → ℕ) (a b : ℕ) :=
  (feasible blocks a b).filter fun h => score w h = optimum blocks w a b

def ends (blocks : Finset Span) (a b : ℕ) :=
  ((Finset.range b).filter fun k => (a,k) ∈ blocks)

def whole (blocks : Finset Span) (w : Span → ℕ) (a b : ℕ) :=
  if (a,b) ∈ blocks then w (a,b) else 0

def bestChild (blocks : Finset Span) (w : Span → ℕ) (a b : ℕ) :=
  let d := optimum blocks w
  max (d (a+1) b) ((ends blocks a b).sup fun k => d a k + d (k+1) b)

def countSets (blocks : Finset Span) (w : Span → ℕ) (a b : ℕ) :=
  (bestSets blocks w a b).card

/-- Executable recurrence as a finite expression. Memoization gives the table in the paper. -/
def table (blocks : Finset Span) (w : Span → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, a, b =>
    if b < a then 0 else
      let go := table blocks w fuel
      whole blocks w a b + max (go (a+1) b)
        ((ends blocks a b).sup fun k => go a k + go (k+1) b)

/-- Count contexts of a marked table cell along winning choices. Each step
selects one child and counts all completions of its sibling. -/
def contexts (blocks : Finset Span) (w : Span → ℕ) (mark : Span) :
    ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a ≤ b ∧ (a,b) = mark then 1 else 0
  | fuel+1, a, b =>
    if b < a then 0 else if (a,b) = mark then 1 else
    let d := optimum blocks w
    let c := countSets blocks w
    let v := bestChild blocks w a b
    let go := contexts blocks w mark fuel
    (if d (a+1) b = v then go (a+1) b else 0) +
      (ends blocks a b).sum fun k =>
        if d a k + d (k+1) b = v then
          go a k * c (k+1) b + c a k * go (k+1) b else 0

end SiteConsistency
-- END SHARED DEFINITIONS
