import Mathlib

open scoped BigOperators

/-! Shared definitions. A graft joins two disjoint copies of finite trees by an
edge between their roots. Labels may repeat; vertices are tree occurrences.
Thus zero-cost edges and repeated observed sequences are permitted. -/
namespace MSTCertificates

structure DistanceLaw {α : Type*} (d : α → α → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

inductive Tree (α : Type*) where
  | tip : α → Tree α
  | graft : Tree α → Tree α → Tree α

@[reducible] def Tree.root {α : Type*} : Tree α → α
  | .tip a => a
  | .graft t _ => t.root

def Tree.nodes {α : Type*} [DecidableEq α] : Tree α → Finset α
  | .tip a => {a}
  | .graft t u => t.nodes ∪ u.nodes

def Tree.cost {α : Type*} (d : α → α → ℝ) : Tree α → ℝ
  | .tip _ => 0
  | .graft t u => t.cost d + u.cost d + d t.root u.root

def Tree.star {α : Type*} (a : α) : List α → Tree α
  | [] => .tip a
  | b :: bs => .graft (Tree.star a bs) (.tip b)

def Tree.map {α β : Type*} (f : α → β) : Tree α → Tree β
  | .tip a => .tip (f a)
  | .graft t u => .graft (t.map f) (u.map f)

inductive Route {α : Type*} : α → α → Type _ where
  | nil (a : α) : Route a a
  | step {a b c : α} : Route b c → Route a c

def Route.edge {α : Type*} (a b : α) : Route a b := .step (.nil b)

def Route.append {α : Type*} {a b c : α} (p : Route a b) (q : Route b c) : Route a c :=
  match p with
  | .nil _ => q
  | .step p' => .step (p'.append q)

def Route.reverse {α : Type*} {a b : α} (p : Route a b) : Route b a :=
  match p with
  | .nil a => .nil a
  | @Route.step _ a b c q => q.reverse.append (Route.edge b a)

def Route.nodes {α : Type*} [DecidableEq α] {a b : α} : Route a b → Finset α
  | .nil a => {a}
  | @Route.step _ a _ _ p => insert a p.nodes

def Route.cost {α : Type*} (d : α → α → ℝ) {a b : α} : Route a b → ℝ
  | .nil _ => 0
  | @Route.step _ a b _ p => d a b + p.cost d

def Route.asTree {α : Type*} {a b : α} : Route a b → Tree α
  | .nil a => .tip a
  | @Route.step _ a _ _ p => .graft (.tip a) p.asTree

/-- Terminal-only labelled trees have the same minimum as the usual metric MST:
identifying equal labels and deleting cycle edges converts one to a usual
spanning tree without increasing cost. -/
def IsMST {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (M : ℝ) : Prop :=
  (∃ t : Tree α, t.nodes = S ∧ t.cost d = M) ∧
    ∀ t : Tree α, t.nodes = S → M ≤ t.cost d

def IsDiameter {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (D : ℝ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, d a b ≤ D) ∧ ∃ a ∈ S, ∃ b ∈ S, d a b = D

def IsSteinerOptimum {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (W : ℝ) : Prop :=
  (∃ t : Tree α, S ⊆ t.nodes ∧ t.cost d = W) ∧
    ∀ t : Tree α, S ⊆ t.nodes → W ≤ t.cost d

noncomputable def certificate (M D : ℝ) : ℝ := (M + D) / 2

noncomputable def ratioCertificate (M D : ℝ) : ℝ := 2 * M / (M + D)

/-- A certified lower bound on terminal-covering walks with prescribed endpoints.
Such walks can be shortcut to Hamiltonian paths in a pseudometric. -/
def PathLowerBound {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (S : Finset α) (a b : α) (H : ℝ) : Prop :=
  ∀ p : Route a b, p.nodes = S → H ≤ p.cost d

abbrev StarLeaf (m : ℕ) := Fin m ⊕ Bool
abbrev StarPoint (m : ℕ) := Option (StarLeaf m)

def radius (m : ℕ) (a b : ℝ) : StarPoint m → ℝ
  | none => 0
  | some (.inl _) => a
  | some (.inr _) => b

def starDistance (m : ℕ) (a b : ℝ) (x y : StarPoint m) : ℝ :=
  if x = y then 0 else radius m a b x + radius m a b y

def starTerminals (m : ℕ) : Finset (StarPoint m) := Finset.univ.image some

def anchor (m : ℕ) (hm : 0 < m) : StarPoint m := some (.inl ⟨0, hm⟩)

def starCharge (m : ℕ) (hm : 0 < m) (a b : ℝ) (x : StarPoint m) : ℝ :=
  if x = anchor m hm then 0 else
    match x with
    | none => 0
    | some _ => radius m a b x + a

def cutStep {α : Type*} (c : α → Bool) (x y : α) : ℕ :=
  if c x = c y then 0 else 1

def Route.crossings {α : Type*} (c : α → Bool) {a b : α} : Route a b → ℕ
  | .nil _ => 0
  | @Route.step _ a b _ p => cutStep c a b + p.crossings c

def cutMetric {α ι : Type*} [Fintype ι] (c : ι → α → Bool) (w : ι → ℝ)
    (x y : α) : ℝ := ∑ i, w i * (cutStep (c i) x y : ℝ)

def residual {α ι : Type*} [Fintype ι] (d : α → α → ℝ)
    (c : ι → α → Bool) (w : ι → ℝ) (x y : α) : ℝ := d x y - cutMetric c w x y

structure AdmissibleCuts {α ι : Type*} [DecidableEq α] [Fintype ι]
    (d : α → α → ℝ) (S : Finset α) (c : ι → α → Bool) (w : ι → ℝ) : Prop where
  nonnegative : ∀ i, 0 ≤ w i
  splits : ∀ i, ∃ x ∈ S, ∃ y ∈ S, c i x ≠ c i y
  dominated : ∀ x ∈ S, ∀ y ∈ S, cutMetric c w x y ≤ d x y

noncomputable def splitCertificate {α ι : Type*} [Fintype ι] (d : α → α → ℝ)
    (c : ι → α → Bool) (w : ι → ℝ) (N : ℝ) (a b : α) : ℝ :=
  (N + 2 * (∑ i, w i) - cutMetric c w a b + d a b) / 2

end MSTCertificates
