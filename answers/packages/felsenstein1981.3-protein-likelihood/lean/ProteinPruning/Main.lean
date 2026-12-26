module
public import ProteinPruning.Defs

public noncomputable section
namespace ProteinPruning

private theorem sum_flatMap_weights {α : Type} (items : List α) (f : α → List ℝ) :
    (items.flatMap f).sum = (items.map fun a => (f a).sum).sum := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem sum_states (f : AA → ℝ) : ((List.finRange 20).map f).sum = ∑ i, f i := by
  have hAll : (List.finRange 20).toFinset = (Finset.univ : Finset AA) := by
    ext i
    simp [List.mem_finRange]
  rw [← List.sum_toFinset f (List.nodup_finRange 20), hAll]

private theorem sum_scaled (a : ℝ) (values : List ℝ) :
    (values.map (a * ·)).sum = a * values.sum := by
  induction values with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem sum_assignments (left right : List ℝ) (a b : ℝ) :
    (left.flatMap fun u => right.map fun v => (a * u) * (b * v)).sum =
      (a * left.sum) * (b * right.sum) := by
  rw [sum_flatMap_weights]
  have hInner (u : ℝ) : (right.map fun v => (a * u) * (b * v)).sum =
      (a * u) * (b * right.sum) := by
    rw [List.sum_map_mul_left, sum_scaled]
  simp only [hInner, List.sum_map_mul_right, sum_scaled]

theorem prune_sum (x : Observation) (T : Tree) (i : AA) :
    message x T i = (weights x T i).sum := by
  induction T generalizing i with
  | tip taxon => simp [message, weights]
  | fork L R a b ihA ihB =>
    rw [message, weights, sum_flatMap_weights]
    have hPair (j : AA) :
        ((List.finRange 20).flatMap fun k =>
          (weights x a j).flatMap fun u =>
            (weights x b k).map fun v => (L i j * u) * (R i k * v)).sum =
        (L i j * message x a j) * (∑ k, R i k * message x b k) := by
      rw [sum_flatMap_weights]
      simp only [sum_assignments, ← ihA, ← ihB, sum_states, Finset.mul_sum]
    simp only [hPair, sum_states, Finset.sum_mul]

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
  simp only [best]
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
