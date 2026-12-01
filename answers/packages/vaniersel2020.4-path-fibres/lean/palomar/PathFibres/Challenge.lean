module

public import Mathlib

public section

namespace PathFibres

/-- Paths inside a specified vertex set, with zero-length paths allowed. -/
def linked {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) (u v : Fin m) : Prop :=
  ∃ d : ℕ, ∃ p : Fin (d+1) ↪ Fin m,
    p 0 = u ∧ p (Fin.last d) = v ∧ (∀ i, p i ∈ U) ∧
    ∀ i : Fin d, G.Adj (p i.castSucc) (p i.succ)

def connectedOn {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, linked G U u v

def biconnectedOn {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) : Prop :=
  3 ≤ U.ncard ∧ connectedOn G U ∧ ∀ v ∈ U, connectedOn G (U \ {v})

/-- Edges are counted once, by their increasing ordered representation. -/
noncomputable def edgeCount {m : ℕ} (G : SimpleGraph (Fin m)) (U : Set (Fin m)) : ℕ :=
  {e : Fin m × Fin m | e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 < e.2 ∧ G.Adj e.1 e.2}.ncard

structure Labeled (n m : ℕ) where
  graph : SimpleGraph (Fin m)
  leaf : Fin n ↪ Fin m

structure Data (n : ℕ) where
  full : Bool
  rows : Fin n → Fin n → Multiset ℕ
  nonempty : ∀ x y, x < y → 0 < (rows x y).card
  positive : ∀ x y, x < y → ∀ d ∈ rows x y, 0 < d
  shortestSingle : full = false → ∀ x y, x < y → (rows x y).card = 1

def positions {n : ℕ} (D : Data n) : ℕ :=
  ∑ x : Fin n, ∑ y : Fin n, if x < y then ((D.rows x y).map (fun d => d-1)).sum else 0

def path {n m : ℕ} (H : Labeled n m) (x y : Fin n) (d : ℕ)
    (p : Fin (d+1) ↪ Fin m) : Prop :=
  p 0 = H.leaf x ∧ p (Fin.last d) = H.leaf y ∧
    ∀ i : Fin d, H.graph.Adj (p i.castSucc) (p i.succ)

def fits {n m : ℕ} (D : Data n) (H : Labeled n m) : Prop :=
  ∀ x y, x < y → if D.full = true then
    ∀ d : ℕ, (D.rows x y).count d = {p : Fin (d+1) ↪ Fin m | path H x y d p}.ncard
    else D.rows x y = {H.graph.dist (H.leaf x) (H.leaf y)}

noncomputable def degree {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : ℕ :=
  (G.neighborSet v).ncard

def level {m : ℕ} (G : SimpleGraph (Fin m)) (k : ℕ) : Prop :=
  ∀ U, biconnectedOn G U → edgeCount G U ≤ U.ncard + k - 1

def shape {n m : ℕ} (H : Labeled n m) (k : ℕ) : Prop :=
  connectedOn H.graph Set.univ ∧ level H.graph k ∧
    (∀ i, degree H.graph (H.leaf i) = 1) ∧
    ∀ v, (∀ i, H.leaf i ≠ v) → degree H.graph v = 2 ∨ degree H.graph v = 3

def saturated {n m : ℕ} (H : Labeled n m) : Prop :=
  ∀ v, (∀ i, H.leaf i ≠ v) → degree H.graph v = 3

def network {n m : ℕ} (D : Data n) (k : ℕ) (H : Labeled n m) : Prop :=
  shape H k ∧ saturated H ∧ fits D H

def core {n m : ℕ} (D : Data n) (k : ℕ) (H : Labeled n m) : Prop :=
  m ≤ n + positions D ∧ shape H k ∧ fits D H

def iso {n m l : ℕ} (H : Labeled n m) (G : Labeled n l) : Prop :=
  ∃ e : Fin m ≃ Fin l, (∀ i, e (H.leaf i) = G.leaf i) ∧
    ∀ u v, H.graph.Adj u v ↔ G.graph.Adj (e u) (e v)

def unbounded {n : ℕ} (D : Data n) (k : ℕ) : Prop :=
  ∀ b, ∃ m, b < m ∧ ∃ H : Labeled n m, network D k H

def exactUnbounded {n : ℕ} (D : Data n) (k : ℕ) : Prop :=
  ∀ b, ∃ m, b < m ∧ ∃ H : Labeled n m, network D k H ∧ ¬ level H.graph (k-1)

/-- Every edge lies on at least one simple path between two taxa. -/
def visible {n m : ℕ} (H : Labeled n m) : Prop :=
  ∀ u v, H.graph.Adj u v → ∃ x y d (p : Fin (d+1) ↪ Fin m) (i : Fin d),
    x ≠ y ∧ path H x y d p ∧ p i.castSucc = u ∧ p i.succ = v

end PathFibres

namespace PathFibresChallenge
open PathFibres

theorem infinite_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n) :
    unbounded D k ↔ ∃ m, ∃ H : Labeled n m, core D k H ∧ ¬ saturated H := by
  sorry

theorem finite_fibre {n m k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n)
    (h : ¬ unbounded D k) (H : Labeled n m) :
    network D k H ↔ core D k H ∧ saturated H := by
  sorry

theorem exact_infinite_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n) :
    exactUnbounded D k ↔ ∃ m, ∃ H : Labeled n m, core D k H ∧ ¬ saturated H := by
  sorry

theorem small_competitor {n m k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n)
    (H : Labeled n m) (net : network D k H)
    (amb : ∃ l, ∃ G : Labeled n l, network D k G ∧ ¬ iso H G) :
    ∃ l, l ≤ n + 6 * positions D + 4 ∧ ∃ G : Labeled n l, network D k G ∧ ¬ iso H G := by
  sorry

theorem removable_edge {n m k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) (D : Data n)
    (short : D.full = false) (H R : Labeled n m) (net : network D k H)
    (eqLabels : H.leaf = R.leaf) (u v : Fin m) (edge : H.graph.Adj u v)
    (del : ∀ a b, R.graph.Adj a b ↔ H.graph.Adj a b ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
    (same : fits D R) : unbounded D k := by
  sorry

theorem visible_bound {n m k : ℕ} (hn : 2 ≤ n) (D : Data n) (full : D.full = true)
    (H : Labeled n m) (net : network D k H) (vis : visible H) :
    m ≤ n + positions D := by
  sorry

end PathFibresChallenge
