module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ParametricAlignmentsChallenge

abbrev Point (d : ℕ) := Fin d → ℝ

structure Form (d : ℕ) where
  offset : ℝ
  slopes : Fin d → ℝ

def eval {d : ℕ} (form : Form d) (point : Point d) : ℝ :=
  form.offset + ∑ i, form.slopes i * point i

structure Cell (d : ℕ) where
  baseline : Form d
  cornerCount : ℕ
  corner : Fin cornerCount → Point d

def inCell {d : ℕ} (c : Cell d) (point : Point d) : Prop :=
  ∃ weights : Fin c.cornerCount → ℝ, (∀ j, 0 ≤ weights j) ∧
    (∑ j, weights j) = 1 ∧ ∀ i, point i = ∑ j, weights j * c.corner j i

def witness {d : ℕ} (cells : List (Cell d)) (v : Point d) : Prop :=
  ∃ c ∈ cells, ∃ j, c.corner j = v

def certified {d : ℕ} (domain : Set (Point d)) (optimum : Point d → ℝ)
    (cells : List (Cell d)) : Prop :=
  (∀ point ∈ domain, ∃ c ∈ cells, inCell c point) ∧
  (∀ v, witness cells v → v ∈ domain) ∧
  ∀ c ∈ cells, ∀ point, inCell c point → optimum point = eval c.baseline point

def isEnvelope {d : ℕ} (domain : Set (Point d)) (optimum : Point d → ℝ)
    (baseline : Set (Form d)) : Prop :=
  ∀ point ∈ domain, IsLeast { y | ∃ form ∈ baseline, eval form point = y } (optimum point)

structure Edge (n d : ℕ) (Label : Type) where
  source : Fin n
  target : Fin n
  cost : Form d
  label : Option Label

structure DAG (n d : ℕ) (Label : Type) where
  edges : List (Edge n d Label)
  start : Fin n
  finish : Fin n
  forward : ∀ e ∈ edges, e.source < e.target

abbrev Path (n d : ℕ) (Label : Type) := List (Edge n d Label)

def walks {n d : ℕ} {Label : Type} (graph : DAG n d Label) :
    Fin n → Fin n → Path n d Label → Prop
  | u, v, [] => u = v
  | u, v, e :: tail => e ∈ graph.edges ∧ e.source = u ∧ walks graph e.target v tail

def pathForm {n d : ℕ} {Label : Type} (path : Path n d Label) : Form d :=
  ⟨(path.map (fun e => e.cost.offset)).sum,
   fun i => (path.map (fun e => e.cost.slopes i)).sum⟩

def pathCost {n d : ℕ} {Label : Type} (path : Path n d Label) (point : Point d) : ℝ :=
  eval (pathForm path) point

def limit {d : ℕ} (optimum : Point d → ℝ) (multiplier : ℝ) (slack : Form d)
    (point : Point d) : ℝ :=
  multiplier * optimum point + eval slack point

def isMinimum {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (start finish : Fin n) (point : Point d) (lowest : ℝ) : Prop :=
  IsLeast { y | ∃ path, walks graph start finish path ∧ pathCost path point = y } lowest

def qualifyingCompletion {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (bound : Point d → ℝ) (endpoint : Fin n)
    (initial : Path n d Label) : Prop :=
  ∃ θ ∈ domain, ∃ rest, walks graph endpoint graph.finish rest ∧
    pathCost (initial ++ rest) θ ≤ bound θ

def possibleLabel {n d : ℕ} {Label : Type} (graph : DAG n d Label)
    (domain : Set (Point d)) (bound : Point d → ℝ) (column : Label) : Prop :=
  ∃ θ ∈ domain, ∃ path, walks graph graph.start graph.finish path ∧ pathCost path θ ≤ bound θ ∧
    ∃ e ∈ path, e.label = some column

def omitsLabel {n d : ℕ} {Label : Type} (column : Label) (path : Path n d Label) : Prop :=
  ∀ e ∈ path, e.label ≠ some column

def departure {n : ℕ} (reference : List (Fin n × Fin n)) (advance : Fin n × Fin n) : Bool :=
  reference.any (fun known => decide (known.1 = advance.1 ∧ known.2 ≠ advance.2))

def departures {n : ℕ} (reference used : List (Fin n × Fin n)) : ℕ :=
  (used.filter (departure reference)).length

def advancesCounter {n : ℕ} (reference : List (Fin n × Fin n)) (cap : ℕ) :
    ℕ → List (Fin n × Fin n) → ℕ → Prop
  | count, [], terminal => count = terminal ∧ terminal ≤ cap
  | count, edge :: tail, terminal =>
    let next := count + if departure reference edge then 1 else 0
    next ≤ cap ∧ advancesCounter reference cap next tail terminal

end ParametricAlignmentsChallenge
