module
public import ProteinPruning.Defs

public noncomputable section
namespace ProteinPruning

theorem prune_sum (x : Observation) (T : Tree) (i : AA) :
    message x T i = (weights x T i).sum := by
  sorry

theorem protein_site (π : AA → ℝ) (x : Observation) (T : Tree)
    (_hπ : prior π) (_hT : markov T) : site π x T = direct π x T := by
  unfold site direct
  simp only [prune_sum]

theorem same_conditional_vector (x y : Observation) (T : Tree) (h : agreeBelow x y T) :
    message x T = message y T := by
  induction T with
  | tip t => exact h
  | fork L R a b ihA ihB =>
    obtain ⟨ha, hb⟩ := h
    funext i
    simp only [message, ihA ha, ihB hb]

theorem same_maximizers {Θ : Type} {s : ℕ} (C : Set Θ) (T : Θ → Tree) (π : Θ → AA → ℝ)
    (x : Fin s → Observation) (θ : Θ) (hπ : ∀ η ∈ C, prior (π η)) (hT : ∀ η ∈ C, markov (T η)) :
    best C (fun η => ∏ j, site (π η) (x j) (T η)) θ ↔
      best C (fun η => ∏ j, direct (π η) (x j) (T η)) θ := by
  have equal (η : Θ) (hη : η ∈ C) :
      (∏ j, site (π η) (x j) (T η)) = ∏ j, direct (π η) (x j) (T η) :=
    Finset.prod_congr rfl fun j _ => protein_site (π η) (x j) (T η) (hπ η hη) (hT η hη)
  constructor
  · rintro ⟨hθ, h⟩
    refine ⟨hθ, fun η hη => ?_⟩
    rw [← equal η hη, ← equal θ hθ]
    exact h η hη
  · rintro ⟨hθ, h⟩
    refine ⟨hθ, fun η hη => ?_⟩
    rw [equal η hη, equal θ hθ]
    exact h η hη

end ProteinPruning
