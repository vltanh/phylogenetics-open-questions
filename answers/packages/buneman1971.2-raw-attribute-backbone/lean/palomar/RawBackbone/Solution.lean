module
public import RawBackbone.Results
public section
namespace RawBackboneChallenge
open RawBackbone

/-- Theorem 1. -/
theorem optimal_display {T : Type*} (showing : T → Finset ℕ)
    (feasible : Finset ℕ → Prop) (score : Finset ℕ → ℕ)
    (sound : ∀ t, feasible (showing t))
    (exact_tree : ∀ I, feasible I → ∃ t, showing t = I) (tree : T) :
    Optimal (fun _ : T => True) (fun t => score (showing t)) tree ↔
      Optimal feasible score (showing tree) := by
  exact RawBackbone.optimal_display showing feasible score sound exact_tree tree

/-- Theorem 2. -/
theorem residual_extrema (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) :
    Cut r s t (low r s) ∧ Cut r s t (high r t) ∧
      ∀ C, Cut r s t C → low r s ⊆ C ∧ C ⊆ high r t := by
  exact RawBackbone.residual_extrema r s t refl trans separated

/-- Theorem 2. -/
theorem always_picked (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) (L : Set ℕ) (v : ℕ) :
    (∀ C, Cut r s t C → picked L C v) ↔
      (v ∈ L ∧ r s v) ∨ (v ∉ L ∧ r v t) := by
  exact RawBackbone.always_picked r s t refl trans separated L v

/-- Theorem 2. -/
theorem sometimes_picked (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) (L : Set ℕ) (v : ℕ) :
    (∃ C, Cut r s t C ∧ picked L C v) ↔
      (v ∈ L ∧ ¬r v t) ∨ (v ∉ L ∧ ¬r s v) := by
  exact RawBackbone.sometimes_picked r s t refl trans separated L v

/-- Theorem 3. -/
theorem branch_status {B F : Type*} (win : B → Prop) (localOpt : B → F → Prop)
    (globalOpt choose : F → Prop)
    (decomp : ∀ f, globalOpt f ↔ ∃ b, win b ∧ localOpt b f) :
    ((∀ f, globalOpt f → choose f) ↔ ∀ b, win b → ∀ f, localOpt b f → choose f) ∧
    ((∃ f, globalOpt f ∧ choose f) ↔ ∃ b, win b ∧ ∃ f, localOpt b f ∧ choose f) := by
  exact RawBackbone.branch_status win localOpt globalOpt choose decomp

/-- Theorem 4. -/
theorem graph_patterns (bad : ℕ → ℕ → Prop) (symm : ∀ a b, bad a b → bad b a)
    (u v : ℕ) (different : u ≠ v) : fourPatterns bad u v ↔ bad u v := by
  exact RawBackbone.graph_patterns bad symm u v different

/-- Theorem 5. -/
theorem gap_stability (bestIn bestOut newIn newOut budget : ℤ)
    (drift : bestIn - bestOut - (newIn - newOut) ≤ budget)
    (small : budget < bestIn - bestOut) : newOut < newIn := by
  exact RawBackbone.gap_stability bestIn bestOut newIn newOut budget drift small

end RawBackboneChallenge
