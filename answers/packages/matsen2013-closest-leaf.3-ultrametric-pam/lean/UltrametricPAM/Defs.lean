import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

/-! Independent definitions shared verbatim with the Palomar Challenge. -/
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

/-- A leaf position, independent of the names of taxa. -/
@[reducible] def Leaf : Shape → Type
  | .leaf => Unit
  | .node l r => Leaf l ⊕ Leaf r

@[reducible] def Heights : Shape → Type
  | .leaf => Unit
  | .node l r => ℝ × Heights l × Heights r

/-- Nonnegative, nondecreasing heights on every path toward the root. -/
def HeightBound : {t : Shape} → Heights t → ℝ → Prop
  | .leaf, _, b => 0 ≤ b
  | .node _ _, h, b => h.1 ≤ b ∧ HeightBound h.2.1 h.1 ∧ HeightBound h.2.2 h.1

def selected : {t : Shape} → Selection t → Leaf t → Bool
  | .leaf, s, _ => s
  | .node _ _, s, .inl i => selected s.1 i
  | .node _ _, s, .inr i => selected s.2 i

/-- The height of the least common ancestor, the usual dendrogram distance. -/
def leafDistance : {t : Shape} → Heights t → Leaf t → Leaf t → ℝ
  | .leaf, _, _, _ => 0
  | .node _ _, h, .inl i, .inl j => leafDistance h.2.1 i j
  | .node _ _, h, .inr i, .inr j => leafDistance h.2.2 i j
  | .node _ _, h, .inl _, .inr _ => h.1
  | .node _ _, h, .inr _, .inl _ => h.1

/-- Sum of a function over all leaves, implemented structurally. -/
def leafSum : {t : Shape} → (Leaf t → ℝ) → ℝ
  | .leaf, f => f ()
  | .node _ _, f => leafSum (fun i => f (.inl i)) + leafSum (fun i => f (.inr i))

/-- The minimum distance to a selected leaf; `b` is the value for an empty selection. -/
def nearest : {t : Shape} → Heights t → Selection t → Leaf t → ℝ → ℝ
  | .leaf, _, s, _, b => if (s : Bool) then 0 else b
  | .node _ _, h, s, i, b =>
      if count s = 0 then b else
        match i with
        | .inl j => nearest h.2.1 s.1 j h.1
        | .inr j => nearest h.2.2 s.2 j h.1

/-- The weighted (unnormalized) average distance to a closest leaf. -/
def adcl {t : Shape} (h : Heights t) (m : Leaf t → ℝ) (s : Selection t) (b : ℝ) : ℝ :=
  leafSum (fun i => m i * nearest h s i b)

/-- Weights of the laminar hit-coverage representation. -/
def coverageWeights : {t : Shape} → Heights t → (Leaf t → ℝ) → ℝ → Weights t
  | .leaf, _, m, b => b * m ()
  | .node _ _, h, m, b =>
      ((b - h.1) * leafSum m,
       coverageWeights h.2.1 (fun i => m (.inl i)) h.1,
       coverageWeights h.2.2 (fun i => m (.inr i)) h.1)

def CostLocalBound {t : Shape} (h : Heights t) (m : Leaf t → ℝ)
    (s : Selection t) (b epsilon : ℝ) : Prop :=
  ∀ s', count s' = count s → diff s s' = 1 → adcl h m s b ≤ adcl h m s' b + epsilon

/-- Clipping at height `r` preserves the hierarchy. -/
def clipHeights : {t : Shape} → Heights t → ℝ → Heights t
  | .leaf, _, _ => ()
  | .node _ _, h, r => (max (h.1 - r) 0, clipHeights h.2.1 r, clipHeights h.2.2 r)

def placementDistance {t : Shape} (h : Heights t) (r : ℝ) (a j : Leaf t) : ℝ :=
  max r (leafDistance h a j) - r / 2

def placementNearest {t : Shape} (h : Heights t) (r : ℝ) (s : Selection t)
    (a : Leaf t) (b : ℝ) : ℝ :=
  nearest (clipHeights h r) s a (max (b-r) 0) + r / 2

/-- One layer assigns mass to anchors at a common height; singleton masses suffice. -/
abbrev Layer (t : Shape) := ℝ × (Leaf t → ℝ)

def ValidLayer {t : Shape} (p : Layer t) : Prop := 0 ≤ p.1 ∧ ∀ a, 0 ≤ p.2 a

def layerCost {t : Shape} (h : Heights t) (b : ℝ) (p : Layer t) (s : Selection t) : ℝ :=
  adcl (clipHeights h p.1) p.2 s (max (b-p.1) 0) + (p.1/2) * leafSum p.2

def layerBaseline {t : Shape} (b : ℝ) (p : Layer t) : ℝ :=
  (max (b-p.1) 0) * leafSum p.2 + (p.1/2) * leafSum p.2

def zeroWeights : (t : Shape) → Weights t
  | .leaf => 0
  | .node l r => (0,zeroWeights l,zeroWeights r)

def addWeights : {t : Shape} → Weights t → Weights t → Weights t
  | .leaf, u, v => u+v
  | .node _ _, u, v => (u.1+v.1,addWeights u.2.1 v.2.1,addWeights u.2.2 v.2.2)

def placementWeights {t : Shape} (h : Heights t) (b : ℝ) : List (Layer t) → Weights t
  | [] => zeroWeights t
  | p::ps => addWeights (coverageWeights (clipHeights h p.1) p.2 (max (b-p.1) 0))
      (placementWeights h b ps)

def placementCost {t : Shape} (h : Heights t) (b : ℝ)
    (ps : List (Layer t)) (s : Selection t) : ℝ :=
  (ps.map (fun p => layerCost h b p s)).sum

def placementBaseline {t : Shape} (b : ℝ) (ps : List (Layer t)) : ℝ :=
  (ps.map (layerBaseline b)).sum

def PlacementLocalBound {t : Shape} (h : Heights t) (b : ℝ)
    (ps : List (Layer t)) (s : Selection t) (epsilon : ℝ) : Prop :=
  ∀ s', count s' = count s → diff s s' = 1 →
    placementCost h b ps s ≤ placementCost h b ps s' + epsilon

end UltrametricPAM
