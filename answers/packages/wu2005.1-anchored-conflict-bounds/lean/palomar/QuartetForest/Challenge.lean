import Mathlib

open scoped BigOperators Classical ENNReal

namespace QuartetForest

abbrev State := Fin 3
abbrev Row := Fin 5 → State
abbrev Cost := ℝ≥0∞

structure PanelSystem (q p : ℕ) where
  slot : Fin p → Fin 5 ↪ Fin q
  rows : Fin p → Finset Row

abbrev Node (q p : ℕ) := Fin q ⊕ Fin p

def PanelSystem.incident {q p : ℕ} (F : PanelSystem q p) (v : Fin q) (f : Fin p) : Prop :=
  ∃ j, F.slot f j = v

def PanelSystem.Adj {q p : ℕ} (F : PanelSystem q p) : Node q p → Node q p → Prop
  | .inl v, .inr f => F.incident v f
  | .inr f, .inl v => F.incident v f
  | _, _ => False

def PanelSystem.graph {q p : ℕ} (F : PanelSystem q p) : SimpleGraph (Node q p) where
  Adj := F.Adj
  symm := by
    constructor
    intro u v
    cases u <;> cases v <;> simp [PanelSystem.Adj]
  loopless := by
    constructor
    intro u
    cases u <;> simp [PanelSystem.Adj]

def PanelSystem.Satisfies {q p : ℕ} (F : PanelSystem q p) (x : Fin q → State) : Prop :=
  ∀ f, (fun j => x (F.slot f j)) ∈ F.rows f

noncomputable def totalCost {q : ℕ} (c : Fin q → State → Cost) (x : Fin q → State) : Cost :=
  ∑ v, c v (x v)

noncomputable def PanelSystem.optimum {q p : ℕ} (F : PanelSystem q p)
    (c : Fin q → State → Cost) : Cost :=
  sInf {a | ∃ x, F.Satisfies x ∧ totalCost c x = a}

noncomputable def PanelSystem.pinned {q p : ℕ} (F : PanelSystem q p)
    (c : Fin q → State → Cost) (v : Fin q) (t : State) : Cost :=
  sInf {a | ∃ x, F.Satisfies x ∧ x v = t ∧ totalCost c x = a}

noncomputable def PanelSystem.message {q p : ℕ} (F : PanelSystem q p)
    (c : Fin q → State → Cost) : ℕ → Node q p → Node q p → State → Cost
  | 0, _, _, _ => 0
  | fuel + 1, .inl v, .inr f, t =>
      c v t + ∑ g ∈ (Finset.univ.filter fun g => g ≠ f ∧ F.incident v g),
        F.message c fuel (.inr g) (.inl v) t
  | fuel + 1, .inr f, .inl v, t =>
      sInf {z | ∃ a ∈ F.rows f, (∀ j, F.slot f j = v → a j = t) ∧
        z = ∑ j ∈ (Finset.univ.filter fun j => F.slot f j ≠ v),
          F.message c fuel (.inl (F.slot f j)) (.inr f) (a j)}
  | _ + 1, _, _, _ => ⊤

noncomputable def PanelSystem.localCost {q p : ℕ} (F : PanelSystem q p)
    (c : Fin q → State → Cost) (v : Fin q) (t : State) : Cost :=
  c v t + ∑ f ∈ (Finset.univ.filter fun f => F.incident v f),
    F.message c (q + p) (.inr f) (.inl v) t

noncomputable def PanelSystem.localMin {q p : ℕ} (F : PanelSystem q p)
    (c : Fin q → State → Cost) (v : Fin q) : Cost :=
  sInf (Set.range (F.localCost c v))

def PanelSystem.IsComponentRootMap {q p : ℕ} (F : PanelSystem q p)
    (rootOf : Fin q → Fin q) : Prop :=
  (∀ u, F.graph.Reachable (.inl u) (.inl (rootOf u))) ∧
    ∀ u v, rootOf u = rootOf v ↔ F.graph.Reachable (.inl u) (.inl v)

def roots {q : ℕ} (rootOf : Fin q → Fin q) : Finset (Fin q) :=
  Finset.univ.image rootOf

def PanelSystem.Agrees {q p : ℕ} (F : PanelSystem q p)
    (reference : Finset (Fin q)) (privatePlace : Fin p → Fin 5) : Prop :=
  (∀ f j, F.slot f j ∈ reference ↔ j ≠ privatePlace f) ∧
    (∀ v ∉ reference, ∃! f, F.slot f (privatePlace f) = v)

def AnchoredAssignment {q : ℕ} (reference : Finset (Fin q))
    («partial» : Fin q → State) (x : Fin q → State) : Prop :=
  ∀ v ∈ reference, x v = «partial» v

def compatibleRows5 : Finset Row :=
  {![0, 0, 0, 0, 0],
   ![0, 0, 0, 1, 1],
   ![0, 0, 0, 2, 2],
   ![0, 1, 1, 2, 2],
   ![0, 2, 2, 2, 2],
   ![1, 0, 2, 1, 1],
   ![1, 1, 0, 0, 0],
   ![1, 1, 1, 0, 2],
   ![1, 1, 2, 0, 1],
   ![1, 2, 2, 2, 1],
   ![2, 0, 1, 1, 1],
   ![2, 1, 1, 1, 2],
   ![2, 2, 0, 0, 0],
   ![2, 2, 1, 1, 0],
   ![2, 2, 2, 2, 0]}

theorem forest_value_from_messages {q p : ℕ} (F : PanelSystem q p)
    (hforest : F.graph.IsAcyclic) (c : Fin q → State → Cost)
    (rootOf : Fin q → Fin q) (hr : F.IsComponentRootMap rootOf) :
    F.optimum c = ∑ u ∈ roots rootOf, F.localMin c u := by
  sorry

theorem forest_pins_from_messages {q p : ℕ} (F : PanelSystem q p)
    (hforest : F.graph.IsAcyclic) (c : Fin q → State → Cost)
    (rootOf : Fin q → Fin q) (hr : F.IsComponentRootMap rootOf)
    (v : Fin q) (t : State) :
    F.pinned c v t =
      F.localCost c v t + ∑ u ∈ (roots rootOf).erase (rootOf v), F.localMin c u := by
  sorry

theorem budget_exclusion {q p : ℕ} (F : PanelSystem q p)
    (c : Fin q → State → Cost) (x : Fin q → State) (hx : F.Satisfies x)
    (K : Cost) (hK : totalCost c x ≤ K) (v : Fin q) (t : State)
    (ht : K < F.pinned c v t) :
    x v ≠ t := by
  sorry

theorem five_leaf_projection_unique (i : Fin 5) (a b : Row)
    (ha : a ∈ compatibleRows5) (hb : b ∈ compatibleRows5)
    (h : ∀ j ≠ i, a j = b j) :
    a = b := by
  sorry

theorem anchored_completion_exists_unique {q p : ℕ} (F : PanelSystem q p)
    (reference : Finset (Fin q)) (privatePlace : Fin p → Fin 5)
    (hcoords : F.Agrees reference privatePlace)
    (hrows : ∀ f, F.rows f = compatibleRows5)
    (a : Fin q → State)
    (hextend : ∀ f, ∃ b ∈ F.rows f,
      ∀ j ≠ privatePlace f, b j = a (F.slot f j)) :
    ∃! x, AnchoredAssignment reference a x ∧ F.Satisfies x := by
  sorry

theorem anchored_completion_optimal {q p : ℕ} (F : PanelSystem q p)
    (reference : Finset (Fin q)) (privatePlace : Fin p → Fin 5)
    (hcoords : F.Agrees reference privatePlace)
    (hrows : ∀ f, F.rows f = compatibleRows5)
    (c : Fin q → State → Cost) (a x : Fin q → State)
    (ha : AnchoredAssignment reference a x) (hx : F.Satisfies x) :
    sInf {v | ∃ y, AnchoredAssignment reference a y ∧
      F.Satisfies y ∧ totalCost c y = v} = totalCost c x := by
  sorry

end QuartetForest
