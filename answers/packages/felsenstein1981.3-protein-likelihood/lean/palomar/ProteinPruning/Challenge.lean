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

namespace ProteinPruningChallenge
open ProteinPruning Filter Topology
open scoped BigOperators

theorem prune_sum (x : Observation) (T : Tree) (i : AA) :
    message x T i = (weights x T i).sum := by
  sorry

theorem protein_site (π : AA → ℝ) (x : Observation) (T : Tree)
    (_hπ : prior π) (_hT : markov T) : site π x T = direct π x T := by
  sorry

theorem same_conditional_vector (x y : Observation) (T : Tree) (h : agreeBelow x y T) :
    message x T = message y T := by
  sorry

theorem same_maximizers {Θ : Type} {s : ℕ} (C : Set Θ) (T : Θ → Tree) (π : Θ → AA → ℝ)
    (x : Fin s → Observation) (θ : Θ) (hπ : ∀ η ∈ C, prior (π η)) (hT : ∀ η ∈ C, markov (T η)) :
    best C (fun η => ∏ j, site (π η) (x j) (T η)) θ ↔
      best C (fun η => ∏ j, direct (π η) (x j) (T η)) θ := by
  sorry
end ProteinPruningChallenge
