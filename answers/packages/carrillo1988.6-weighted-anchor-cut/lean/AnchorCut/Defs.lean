module
public import Mathlib
@[expose] public section
noncomputable section
namespace AnchorCut

abbrev Price (α : Type*) := Option α → Option α → ℝ
def metricCost (d : Price α) := (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧
    (∀ x, d x x = 0) ∧ ∀ x y z, d x z ≤ d x y + d y z

structure Edge (R α : Type*) where
  u : R
  v : R
  d : Price α

/-- The anchor occupies increasing columns. Every other row has one occupied column. -/
structure Placement (R : Type*) (p W : Nat) where
  anchor : Fin p ↪o Fin W
  singleton : R → Fin W

def letterAt (s : Fin p → α) (A : Placement R p W) (c : Fin W) : Option α :=
  if h : ∃ i, A.anchor i = c then some (s (Classical.choose h)) else none

def singleAt (x : R → α) (A : Placement R p W) (i : R) (c : Fin W) : Option α :=
  if A.singleton i = c then some (x i) else none

def pairRaw (x : R → α) (A : Placement R p W) (u v : R) (d : Price α) : ℝ :=
  ∑ c, d (singleAt x A u c) (singleAt x A v c)

def anchorRaw (s : Fin p → α) (x : R → α) (A : Placement R p W) (i : R) (d : Price α) : ℝ :=
  ∑ c, d (letterAt s A c) (singleAt x A i c)

def score [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (A : Placement R p W) :=
  (∑ i, anchorRaw s x A i (d i)) + (E.map (fun e => pairRaw x A e.u e.v e.d)).sum

def canonical (f : R → Fin p) : Placement R p p := ⟨(OrderIso.refl _).toOrderEmbedding, f⟩

def base (e : Edge R α) (x : R → α) := e.d (some (x e.u)) (some (x e.v))
def capacity (e : Edge R α) (x : R → α) :=
  e.d (some (x e.u)) none + e.d none (some (x e.v)) - base e x
def unary (s : Fin p → α) (x : R → α) (d : R → Price α) (i : R) (j : Fin p) : ℝ :=
  d i (some (s j)) (some (x i)) + ∑ t, if t = j then 0 else d i (some (s t)) none

def energy [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (f : R → Fin p) :=
  (∑ i, unary s x d i (f i)) + (E.map (fun e =>
      base e x + if f e.u = f e.v then 0 else capacity e x)).sum

def network [Fintype R] (s : Fin p → α) (x : R → α) (d : R → Price α)
    (E : List (Edge R α)) (a b : Fin p) (side : R → Bool) :=
  (∑ i, if side i then unary s x d i a else unary s x d i b) +
    (E.map (fun e => if side e.u = side e.v then 0 else capacity e x)).sum

abbrev Graph (n : Nat) := List (Fin n × Fin n)
def cut (G : Graph n) (f : Fin n → Fin 3) :=
  (G.filter (fun e => f e.1 != f e.2)).length
def degree (G : Graph n) (v : Fin n) :=
  (G.filter (fun e => e.1 == v || e.2 == v)).length
def feasible (T : Fin 3 → Fin n) (f : Fin n → Fin 3) := ∀ i, f (T i) = i
def cutOpt (G : Graph n) (T : Fin 3 → Fin n) : Nat :=
  sInf {k | ∃ f, feasible T f ∧ cut G f = k}
def terminalBase (G : Graph n) (T : Fin 3 → Fin n) : Nat :=
  ∑ i, 2 * degree G (T i) * (2 + if i = 0 then 0 else 1)

abbrev Copies (G : Graph n) (T : Fin 3 → Fin n) := Σ i : Fin 3, Fin (2 * degree G (T i))
abbrev HardRow (G : Graph n) (T : Fin 3 → Fin n) := Fin n ⊕ (Fin G.length ⊕ Copies G T)
def hardLetter (G : Graph n) (T : Fin 3 → Fin n) : HardRow G T → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr i) => i.1
def unitD (x y : Option (Fin 3)) : ℝ := if x = y then 0 else 1

/-- The actual positively weighted pairs: two per edge subdivision and two per pin. -/
def hardScore (G : Graph n) (T : Fin 3 → Fin n) (A : Placement (HardRow G T) 3 W) : ℝ :=
  (∑ j : Fin G.length, (pairRaw (hardLetter G T) A (.inl (G.get j).1) (.inr (.inl j)) unitD +
      pairRaw (hardLetter G T) A (.inl (G.get j).2) (.inr (.inl j)) unitD)) +
  (∑ a : Copies G T, (anchorRaw id (hardLetter G T) A (.inr (.inr a)) unitD +
      pairRaw (hardLetter G T) A (.inl (T a.1)) (.inr (.inr a)) unitD))

def hardOpt (G : Graph n) (T : Fin 3 → Fin n) : ℝ :=
  sInf {z | ∃ (W : Nat) (A : Placement (HardRow G T) 3 W), hardScore G T A = z}

def pin (i y z : Fin 3) : Nat :=
  let b := if i = 0 then 0 else 1
  2 + b + (if y = i then 0 else 1) + (2-b) * (if y = z then 0 else 1)

def penalized (G : Graph n) (T : Fin 3 → Fin n) (f : Fin n → Fin 3) :=
  terminalBase G T + 2 * cut G f + ∑ i, if f (T i) = i then 0 else 2 * degree G (T i)

def boundary (G : Graph n) (X : Finset (Fin n)) :=
  (G.filter (fun e => decide (e.1 ∈ X) != decide (e.2 ∈ X))).length

end AnchorCut
