import Mathlib.Basic.Real.Basic

/-! Binary hierarchies, selections, and nonnegative laminar hit valuations. -/
noncomputable section

namespace UltrametricPAM

inductive Shape where
  | leaf : Shape
  | node : Shape → Shape → Shape
  deriving DecidableEq

@[reducible] def Selection : Shape → Type
  | .leaf => Bool
  | .node l r => Selection l × Selection r

@[reducible] def Weights : Shape → Type
  | .leaf => ℝ
  | .node l r => ℝ × Weights l × Weights r

def count : {t : Shape} → Selection t → ℕ
  | .leaf, s => if (s : Bool) then 1 else 0
  | .node _ _, s => count s.1 + count s.2

/-- Number of leaves selected in the first configuration but not the second. -/
def diff : {t : Shape} → Selection t → Selection t → ℕ
  | .leaf, s, o => if s && !o then 1 else 0
  | .node _ _, s, o => diff s.1 o.1 + diff s.2 o.2

def bonus (w : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else w

def value : {t : Shape} → Weights t → Selection t → ℝ
  | .leaf, w, s => bonus w (count s)
  | .node _ _, w, s =>
      bonus w.1 (count s) + value w.2.1 s.1 + value w.2.2 s.2

def Nonnegative : {t : Shape} → Weights t → Prop
  | .leaf, w => (0 : ℝ) ≤ (w : ℝ)
  | .node _ _, w => 0 ≤ w.1 ∧ Nonnegative w.2.1 ∧ Nonnegative w.2.2

/-- One leaf present only in the first configuration moves to the second. -/
inductive Transfer : {t : Shape} → Selection t → Selection t →
    Selection t → Selection t → Prop
  | leaf : Transfer (t := .leaf) true false false true
  | left {l r : Shape} {s o s' o' : Selection l} (a b : Selection r) :
      Transfer s o s' o' → Transfer (t := .node l r) (s,a) (o,b) (s',a) (o',b)
  | right {l r : Shape} {s o s' o' : Selection r} (a b : Selection l) :
      Transfer s o s' o' → Transfer (t := .node l r) (a,s) (b,o) (a,s') (b,o')

/-- A selected-only leaf and an other-only leaf are simultaneously exchanged. -/
inductive Exchange : {t : Shape} → Selection t → Selection t →
    Selection t → Selection t → Prop
  | left {l r : Shape} {s o s' o' : Selection l} (a b : Selection r) :
      Exchange s o s' o' → Exchange (t := .node l r) (s,a) (o,b) (s',a) (o',b)
  | right {l r : Shape} {s o s' o' : Selection r} (a b : Selection l) :
      Exchange s o s' o' → Exchange (t := .node l r) (a,s) (b,o) (a,s') (b,o')
  | cross {l r : Shape} {s o s' o' : Selection l} {a b a' b' : Selection r} :
      Transfer s o s' o' → Transfer b a b' a' →
      Exchange (t := .node l r) (s,a) (o,b) (s',a') (o',b')
  | crossRev {l r : Shape} {s o s' o' : Selection l} {a b a' b' : Selection r} :
      Transfer o s o' s' → Transfer a b a' b' →
      Exchange (t := .node l r) (s,a) (o,b) (s',a') (o',b')

/-- A computable stopping certificate: no one-leaf replacement gains more than epsilon. -/
def LocalBound {t : Shape} (w : Weights t) (s : Selection t) (epsilon : ℝ) : Prop :=
  ∀ s', count s' = count s → diff s s' = 1 → value w s' ≤ value w s + epsilon

end UltrametricPAM
