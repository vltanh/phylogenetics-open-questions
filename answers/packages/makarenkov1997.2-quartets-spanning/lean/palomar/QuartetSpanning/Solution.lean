import Mathlib

open scoped BigOperators

namespace QuartetSpanningChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

def treeFourPoint (a b c : ℝ) : Prop :=
  a ≤ max b c ∧ b ≤ max a c ∧ c ≤ max a b

def strictResolved (chosen alternate₁ alternate₂ : ℝ) : Prop :=
  chosen < alternate₁ ∧ chosen < alternate₂

theorem crossing_iff_no_strict_quartet (cross alternate₁ alternate₂ : ℝ)
    (h : treeFourPoint cross alternate₁ alternate₂) :
    (alternate₁ ≤ cross ∧ alternate₂ ≤ cross) ↔
      ¬ strictResolved cross alternate₁ alternate₂ := by
  sorry

def anchored {α : Type*} (d : α → α → ℝ) (r u v : α) : ℝ :=
  (d r u + d r v - d u v) / 2

def weightSymmetric {α : Type*} (g : α → α → ℝ) : Prop :=
  ∀ u v, g u v = g v u

def similarityUltrametric {α : Type*} (g : α → α → ℝ) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
    min (g x y) (g y z) ≤ g x z

def pathOn {α : Type*} (s : Finset α) (p : List α) : Prop :=
  p.Nodup ∧ p.toFinset = s

def greedy {α : Type*} (g : α → α → ℝ) (p : List α) : Prop :=
  ∀ (earlier suffix : List α) (u v w : α),
    p = earlier ++ (u :: v :: suffix) → w ∈ v :: suffix → g u w ≤ g u v

def thresholdIntervals {α : Type*} (g : α → α → ℝ) (p : List α) : Prop :=
  ∀ (earlier middle₁ middle₂ suffix : List α) (u v w : α) (t : ℝ),
    p = earlier ++ (u :: (middle₁ ++ (v :: (middle₂ ++ (w :: suffix))))) →
    t ≤ g u w → t ≤ g u v ∧ t ≤ g v w

theorem greedy_iff_intervals {α : Type*} (g : α → α → ℝ)
    (s : Finset α) (p : List α) (hs : weightSymmetric g)
    (hu : similarityUltrametric g s) (hp : pathOn s p) :
    greedy g p ↔ thresholdIntervals g p := by
  sorry

def undirectedEdge {α : Type*} [LinearOrder α] (u v : α) : α × α :=
  (min u v, max u v)

def pathEdges {α : Type*} [LinearOrder α] (p : List α) : Finset (α × α) :=
  ((p.zip (p.drop 1)).map fun e => undirectedEdge e.1 e.2).toFinset

def spanningTree {α : Type*} [LinearOrder α] (s : Finset α) (edges : Finset (α × α)) : Prop :=
  (∀ e ∈ edges, e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 < e.2) ∧
    edges.card + 1 = s.card ∧
    ∀ u ∈ s, ∀ v ∈ s,
      Relation.ReflTransGen (fun a b => undirectedEdge a b ∈ edges) u v

def edgeTotal {α : Type*} (g : α → α → ℝ) (edges : Finset (α × α)) : ℝ :=
  ∑ e ∈ edges, g e.1 e.2

def maximumSpanningTree {α : Type*} [LinearOrder α]
    (g : α → α → ℝ) (s : Finset α) (edges : Finset (α × α)) : Prop :=
  spanningTree s edges ∧
    ∀ other : Finset (α × α), spanningTree s other → edgeTotal g other ≤ edgeTotal g edges

theorem greedy_iff_maximum_path {α : Type*} [LinearOrder α] (g : α → α → ℝ)
    (s : Finset α) (p : List α) (hs : weightSymmetric g)
    (hu : similarityUltrametric g s) (hn : s.Nonempty) (hp : pathOn s p) :
    greedy g p ↔ maximumSpanningTree g s (pathEdges p) := by
  sorry

def allGreedyMax {α : Type*} [LinearOrder α] (g : α → α → ℝ) (s : Finset α) : Prop :=
  ∀ p : List α, pathOn s p → greedy g p → maximumSpanningTree g s (pathEdges p)

theorem hereditary_greedy_iff {α : Type*} [LinearOrder α] (g : α → α → ℝ)
    (s : Finset α) (hs : weightSymmetric g) :
    similarityUltrametric g s ↔
      ∀ subset : Finset α, subset ⊆ s → subset.Nonempty → allGreedyMax g subset := by
  sorry

theorem triple_checks_suffice {α : Type*} [LinearOrder α] (g : α → α → ℝ)
    (s : Finset α) (hs : weightSymmetric g) :
    similarityUltrametric g s ↔
      ∀ subset : Finset α, subset ⊆ s → subset.card = 3 → allGreedyMax g subset := by
  sorry

def strictGaps {α : Type*} (g : α → α → ℝ) (s : Finset α) (gap : ℝ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s,
    u ≠ v → u ≠ w → v ≠ w → g u w < g u v → gap ≤ g u v - g u w

theorem stable_greedy {α : Type*} (d d₀ : α → α → ℝ) (s : Finset α) (r : α)
    (p : List α) (eps gap : ℝ) (hr : r ∉ s) (hp : pathOn s p)
    (hgap : strictGaps (anchored d₀ r) s gap)
    (herr : ∀ x y : α, |d x y - d₀ x y| ≤ eps)
    (hsmall : eps < gap / 2) (hg : greedy (anchored d r) p) :
    greedy (anchored d₀ r) p := by
  sorry

theorem nearest_region_cut {α : Type*} (d : α → α → ℝ) (side : α → Prop)
    (u v a b : α)
    (hleft : ∀ x, side x → d a u ≤ d x u)
    (hright : ∀ y, ¬ side y → d v b ≤ d v y)
    (hedge : d a b = d a u + d u v + d v b)
    (hpath : ∀ x y, side x → ¬ side y → d x y = d x u + d u v + d v y) :
    ∀ x y, side x → ¬ side y → d a b ≤ d x y := by
  sorry

end

end QuartetSpanningChallenge
