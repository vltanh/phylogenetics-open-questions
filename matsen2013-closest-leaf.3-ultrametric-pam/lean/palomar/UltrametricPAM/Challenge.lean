import Mathlib.Basic.Real.Basic

/-! Independent statements of the accompanying paper. Intentional holes occur only here. -/

noncomputable section

namespace UltrametricPAM

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS

end UltrametricPAM

namespace UltrametricPAMChallenge
open UltrametricPAM

theorem adcl_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t) (epsilon : ℝ)
    (hl : CostLocalBound h m s b epsilon) (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b + (diff s o : ℝ) * epsilon := by
  sorry

theorem adcl_local_is_global {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t)
    (hl : CostLocalBound h m s b 0) (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b := by
  sorry

theorem adcl_global_gap_card {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t) (epsilon : ℝ)
    (hepsilon : 0 ≤ epsilon) (hl : CostLocalBound h m s b epsilon)
    (o : Selection t) (hc : count o = count s) :
    adcl h m s b ≤ adcl h m o b + (count s : ℝ) * epsilon := by
  sorry

theorem nearest_spec {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (s : Selection t) (hs : 0 < count s) (i : Leaf t) :
    (∃ j, selected s j = true ∧ nearest h s i b = leafDistance h i j) ∧
    (∀ j, selected s j = true → nearest h s i b ≤ leafDistance h i j) := by
  sorry

theorem coverage_identity {t : Shape} (h : Heights t) (m : Leaf t → ℝ)
    (s : Selection t) (b : ℝ) :
    value (coverageWeights h m b) s = b * leafSum m - adcl h m s b := by
  sorry

theorem coverage_nonnegative {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) : Nonnegative (coverageWeights h m b) := by
  sorry

theorem surplus_transfer {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s o : Selection t) (hlt : count o < count s) :
    ∃ s' o', Transfer s o s' o' ∧ value w s + value w o ≤ value w s' + value w o' := by
  sorry

theorem balanced_exchange {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s o : Selection t) (hc : count s = count o) (hd : 0 < diff s o) :
    ∃ s' o', Exchange s o s' o' ∧ value w s + value w o ≤ value w s' + value w o' := by
  sorry

theorem local_global_gap {t : Shape} (w : Weights t) (hw : Nonnegative w)
    (s : Selection t) (epsilon : ℝ) (hl : LocalBound w s epsilon)
    (o : Selection t) (hc : count o = count s) :
    value w o ≤ value w s + (diff s o : ℝ) * epsilon := by
  sorry

theorem perturbed_global_gap {t : Shape} (h : Heights t) (b : ℝ) (hb : HeightBound h b)
    (m : Leaf t → ℝ) (hm : ∀ i, 0 ≤ m i) (s : Selection t)
    (approx : Selection t → ℝ) (epsilon eta : ℝ)
    (close : ∀ a, count a = count s → |approx a - adcl h m a b| ≤ eta)
    (hl : ∀ a, count a = count s → diff s a = 1 → approx s ≤ approx a + epsilon)
    (o : Selection t) (hc : count o = count s) :
    approx s ≤ approx o + (diff s o : ℝ) * (epsilon + 2 * eta) + 2 * eta := by
  sorry

theorem leafDistance_ultra {t : Shape} (h : Heights t) (b : ℝ)
    (hb : HeightBound h b) (i j k : Leaf t) :
    leafDistance h i k ≤ max (leafDistance h i j) (leafDistance h j k) := by
  sorry

end UltrametricPAMChallenge
