import Mathlib

open scoped BigOperators

namespace TraceIndicesChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

structure ParentTree (n : ℕ) where
  parent : Fin n → Option (Fin n)
  earlier : ∀ child p, parent child = some p → p.val < child.val
  uniqueRoot : ∀ v, parent v = none ↔ v.val = 0

def adjacent {n : ℕ} (t : ParentTree n) (u v : Fin n) : Prop :=
  t.parent u = some v ∨ t.parent v = some u

def tip {n : ℕ} (t : ParentTree n) (u : Fin n) : Prop :=
  (Finset.univ.filter (adjacent t u)).card = 1

abbrev Position {n : ℕ} (length : Fin n → ℕ) := Σ v, Fin (length v)

structure EdgeMatching {n : ℕ} (t : ParentTree n) (length : Fin n → ℕ) where
  pair : Position length → Position length → Prop
  symmetric : Symmetric pair
  joinsEdge : ∀ p q, pair p q → adjacent t p.1 q.1
  uniquePartner : ∀ p q r, pair p q → pair p r → q.1 = r.1 → q = r
  inOrder : ∀ p₁ p₂ q₁ q₂, pair p₁ q₁ → pair p₂ q₂ →
    p₁.1 = p₂.1 → q₁.1 = q₂.1 → p₁.2.val < p₂.2.val → q₁.2.val < q₂.2.val

theorem one_position_per_vertex {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (p q : Position length)
    (connected : Relation.ReflTransGen h.pair p q) (sameVertex : p.1 = q.1) :
    p = q := by
  sorry

def groups {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} (h : EdgeMatching t length) :
    Finset (Finset (Position length)) :=
  Finset.univ.image fun p => Finset.univ.filter fun q => Relation.ReflTransGen h.pair p q

def componentColumn {n : ℕ} {length : Fin n → ℕ} {α : Type}
    (label : Position length → α) (component : Finset (Position length)) (v : Fin n) : Option α :=
  if existsHere : ∃ p, p ∈ component ∧ p.1 = v
  then some (label (Classical.choose existsHere))
  else none

def actualCost {n : ℕ} {α : Type} (t : ParentTree n)
    (c : α → α → ℝ) (col : Fin n → α) : ℝ :=
  ∑ v : Fin n, (t.parent v).elim 0 (fun p => c (col p) (col v))

def partnerSymbol {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} {α : Type}
    (h : EdgeMatching t length) (label : Position length → α)
    (v : Fin n) (p : Position length) : Option α :=
  if partner : ∃ q, h.pair p q ∧ q.1 = v
  then some (label (Classical.choose partner))
  else none

def edgeReplay {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ} {α : Type}
    (h : EdgeMatching t length) (label : Position length → α)
    (c : Option α → Option α → ℝ) (u v : Fin n) : ℝ :=
  (∑ i : Fin (length u), c (some (label ⟨u, i⟩)) (partnerSymbol h label v ⟨u, i⟩)) +
    ∑ j : Fin (length v),
      if partnerSymbol h label u ⟨v, j⟩ = none then c none (some (label ⟨v, j⟩)) else 0

theorem replay_decomposes {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α)
    (c : Option α → Option α → ℝ) (hgap : c none none = 0) :
    (∑ v : Fin n, (t.parent v).elim 0 (fun p => edgeReplay h label c p v)) =
    ∑ component ∈ groups h, actualCost t c (componentColumn label component) := by
  sorry

def conditionalCost {n : ℕ} {α : Type} (t : ParentTree n)
    (c : α → α → ℝ) (col : Fin n → α) : ℝ :=
  sInf {value | ∃ choices : Fin n → α, (∀ v, tip t v → choices v = col v) ∧
    value = actualCost t c choices}

def touchesTip {n : ℕ} {t : ParentTree n} {length : Fin n → ℕ}
    (comp : Finset (Position length)) : Prop :=
  ∃ p ∈ comp, tip t p.1

def retainedCost {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α) (c : Option α → Option α → ℝ) : ℝ :=
  ∑ comp ∈ (groups h).filter (touchesTip (t := t)),
    conditionalCost t c (componentColumn label comp)

def historyReplay {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α) (c : Option α → Option α → ℝ) : ℝ :=
  ∑ v : Fin n, (t.parent v).elim 0 (fun p => edgeReplay h label c p v)

theorem conditional_le_replay {n : ℕ} {α : Type} {t : ParentTree n} {length : Fin n → ℕ}
    (h : EdgeMatching t length) (label : Position length → α) (c : Option α → Option α → ℝ)
    (hc : ∀ a b, 0 ≤ c a b) (hgap : c none none = 0) :
    retainedCost h label c ≤ historyReplay h label c := by
  sorry

structure Phylogeny (k : ℕ) where
  n : ℕ
  topology : ParentTree n
  place : Fin k → Fin n
  uniqueTip : Function.Injective place
  allTips : ∀ v, tip topology v ↔ ∃ leaf, place leaf = v

def taxonScore {k : ℕ} {α : Type} (c : α → α → ℝ) (a : Fin k → α)
    (t : Phylogeny k) : ℝ :=
  sInf {value | ∃ f : Fin t.n → α, (∀ i, f (t.place i) = a i) ∧
    value = actualCost t.topology c f}

def validMetric {α : Type} (c : α → α → ℝ) : Prop :=
  (∀ x, c x x = 0) ∧ (∀ x y, c x y = c y x) ∧ (∀ x y, 0 ≤ c x y) ∧
    ∀ x y z, c x z ≤ c x y + c y z

def realizesTips {n : ℕ} {α : Type} {length : Fin n → ℕ} (t : ParentTree n)
    (label : Position length → α) (observed : Fin n → List α) : Prop :=
  ∀ v, tip t v → List.ofFn (fun i : Fin (length v) => label ⟨v, i⟩) = observed v

def exactHistoryCost {n : ℕ} {α : Type} (t : ParentTree n) (observed : Fin n → List α)
    (c : Option α → Option α → ℝ) : ℝ :=
  sInf {cost | ∃ (length : Fin n → ℕ) (h : EdgeMatching t length) (label : Position length → α),
    realizesTips t label observed ∧ cost = historyReplay h label c}

theorem exact_optimum_matches_conditional {n : ℕ} {α : Type} [Fintype α]
    {t : ParentTree n} {length : Fin n → ℕ} (h : EdgeMatching t length)
    (label : Position length → α) (observed : Fin n → List α) (c : Option α → Option α → ℝ)
    (metric : validMetric c) (feasible : realizesTips t label observed)
    (optimal : historyReplay h label c = exactHistoryCost t observed c) :
    retainedCost h label c = historyReplay h label c := by
  sorry

def stateEdge {α : Type} [LinearOrder α] (x y : α) : α × α := (min x y, max x y)

def stateTree {α : Type} [LinearOrder α] (states : Finset α)
    (edges : Finset (α × α)) : Prop :=
  (∀ e ∈ edges, e.1 < e.2 ∧ e.1 ∈ states ∧ e.2 ∈ states) ∧
    edges.card + 1 = states.card ∧
    ∀ u ∈ states, ∀ v ∈ states,
      Relation.ReflTransGen (fun x y => stateEdge x y ∈ edges) u v

theorem minimum_is_steiner {k : ℕ} {α : Type} [LinearOrder α] [Fintype α]
    (a : Fin k → α) (c : α → α → ℝ) (hk : 3 ≤ k) (hc : validMetric c) :
    sInf {score | ∃ t : Phylogeny k, score = taxonScore c a t} =
    sInf {score | ∃ (states : Finset α) (edges : Finset (α × α)),
      (∀ i, a i ∈ states) ∧ stateTree states edges ∧
        score = ∑ e ∈ edges, c e.1 e.2} := by
  sorry

theorem maximum_is_star {k : ℕ} {α : Type} [Fintype α]
    (a : Fin k → α) (c : α → α → ℝ) (hk : 3 ≤ k) (hc : validMetric c) :
    sSup {score | ∃ t : Phylogeny k, score = taxonScore c a t} =
      sInf {score | ∃ parent : α, score = ∑ i : Fin k, c parent (a i)} := by
  sorry

def ci (m s : ℝ) : ℝ :=
  if s = 0 then 1 else m / s

def ri (m s g : ℝ) : ℝ :=
  if g = m then 1 else (g - s) / (g - m)

theorem index_range (m s g : ℝ) (hm : 0 ≤ m) (hs : m ≤ s) (hg : s ≤ g) :
    ci m s ∈ Set.Icc 0 1 ∧ ri m s g ∈ Set.Icc 0 1 := by
  sorry

def unitCost (x y : Fin 3) : ℝ :=
  if x = y then 0 else 1

def quartetScore (a : Fin 4 → Fin 3) : ℝ :=
  sInf {score | ∃ u v : Fin 3,
    score = unitCost (a 0) u + unitCost (a 1) u + unitCost u v +
      unitCost (a 2) v + unitCost (a 3) v}

def firstColumns : List (Fin 4 → Fin 3) := [![1,2,1,1], ![0,0,1,2]]

def secondColumns : List (Fin 4 → Fin 3) := [![0,0,1,1], ![1,2,1,2]]

def quartetMinimum (a : Fin 4 → Fin 3) : ℝ :=
  ((Finset.univ.image a).card : ℝ) - 1

def quartetMaximum (a : Fin 4 → Fin 3) : ℝ :=
  sInf {score | ∃ center : Fin 3, score = ∑ i : Fin 4, unitCost center (a i)}

theorem witness_indices :
    (firstColumns.map quartetMinimum).sum = 3 ∧ (firstColumns.map quartetScore).sum = 3 ∧
    (firstColumns.map quartetMaximum).sum = 3 ∧ (secondColumns.map quartetMinimum).sum = 2 ∧
    (secondColumns.map quartetScore).sum = 3 ∧ (secondColumns.map quartetMaximum).sum = 4 ∧
      ci 3 3 = 1 ∧ ri 3 3 3 = 1 ∧ ci 2 3 = 2 / 3 ∧ ri 2 3 4 = 1 / 2 := by
  sorry

end

end TraceIndicesChallenge
