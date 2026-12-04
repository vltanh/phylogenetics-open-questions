module
public import Mathlib

@[expose] public noncomputable section
namespace ProteinPruning

abbrev AA := Fin 20
abbrev Kernel := AA → AA → ℝ
abbrev Observation := ℕ → AA → ℝ

/-- A conditional likelihood tree with a given transition matrix on each oriented edge. -/
inductive Tree where
  | tip (taxon : ℕ)
  | fork (leftEdge rightEdge : Kernel) (left right : Tree)

def validEdge (M : Kernel) : Prop := ∀ i, (∀ j, 0 ≤ M i j) ∧ (∑ j, M i j) = 1

def markov : Tree → Prop
  | .tip _ => True
  | .fork L R a b => validEdge L ∧ validEdge R ∧ markov a ∧ markov b

def prior (π : AA → ℝ) : Prop := (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1

def message (x : Observation) : Tree → AA → ℝ
  | .tip t, i => x t i
  | .fork L R a b, i =>
    (∑ j, L i j * message x a j) * (∑ j, R i j * message x b j)

/-- Enumerate one weight for each complete assignment below a vertex, fixing its state. -/
def weights (x : Observation) : Tree → AA → List ℝ
  | .tip t, i => [x t i]
  | .fork L R a b, i =>
    (List.finRange 20).flatMap fun j => (List.finRange 20).flatMap fun k =>
      (weights x a j).flatMap fun u => (weights x b k).map fun v => (L i j * u) * (R i k * v)

def site (π : AA → ℝ) (x : Observation) (T : Tree) : ℝ := ∑ i, π i * message x T i

def direct (π : AA → ℝ) (x : Observation) (T : Tree) : ℝ := ∑ i, π i * (weights x T i).sum

def agreeBelow (x y : Observation) : Tree → Prop
  | .tip t => x t = y t
  | .fork _ _ a b => agreeBelow x y a ∧ agreeBelow x y b

def best {Θ : Type*} (C : Set Θ) (f : Θ → ℝ) (θ : Θ) : Prop := θ ∈ C ∧ ∀ η ∈ C, f η ≤ f θ

end ProteinPruning
