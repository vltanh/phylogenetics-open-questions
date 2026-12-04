module
public import ProteinPruning.Main
public noncomputable section
namespace ProteinPruningChallenge
open ProteinPruning Filter Topology
open scoped BigOperators

theorem prune_sum (x : Observation) (T : Tree) (i : AA) :
    message x T i = (weights x T i).sum := by
  apply ProteinPruning.prune_sum <;> assumption

theorem protein_site (π : AA → ℝ) (x : Observation) (T : Tree)
    (_hπ : prior π) (_hT : markov T) : site π x T = direct π x T := by
  apply ProteinPruning.protein_site <;> assumption

theorem same_conditional_vector (x y : Observation) (T : Tree) (h : agreeBelow x y T) :
    message x T = message y T := by
  apply ProteinPruning.same_conditional_vector <;> assumption

theorem same_maximizers {Θ : Type} {s : ℕ} (C : Set Θ) (T : Θ → Tree) (π : Θ → AA → ℝ)
    (x : Fin s → Observation) (θ : Θ) (hπ : ∀ η ∈ C, prior (π η)) (hT : ∀ η ∈ C, markov (T η)) :
    best C (fun η => ∏ j, site (π η) (x j) (T η)) θ ↔
      best C (fun η => ∏ j, direct (π η) (x j) (T η)) θ := by
  apply ProteinPruning.same_maximizers <;> assumption
end ProteinPruningChallenge
