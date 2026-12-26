module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace RawBackbone

def Optimal {α : Type*} (valid : α → Prop) (score : α → ℕ) (x : α) : Prop :=
  valid x ∧ ∀ y, valid y → score y ≤ score x

def Cut (r : ℕ → ℕ → Prop) (s t : ℕ) (C : Set ℕ) : Prop :=
  s ∈ C ∧ t ∉ C ∧ ∀ u ∈ C, ∀ v, r u v → v ∈ C

def low (r : ℕ → ℕ → Prop) (s : ℕ) : Set ℕ := {v | r s v}
def high (r : ℕ → ℕ → Prop) (t : ℕ) : Set ℕ := {v | ¬r v t}
def picked (left C : Set ℕ) (v : ℕ) : Prop :=
  (v ∈ left ∧ v ∈ C) ∨ (v ∉ left ∧ v ∉ C)

inductive RawRow where
  | anchor
  | personal (owner : ℕ)
  | both (first second : ℕ)

def entry (bad : ℕ → ℕ → Prop) (v : ℕ) : RawRow → Prop
  | .anchor => False
  | .personal u => v = u
  | .both a b => bad a b ∧ (v = a ∨ v = b)

def fourPatterns (bad : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  (∃ a, entry bad u a ∧ entry bad v a) ∧
  (∃ b, entry bad u b ∧ ¬entry bad v b) ∧
  (∃ c, ¬entry bad u c ∧ entry bad v c) ∧
  (∃ d, ¬entry bad u d ∧ ¬entry bad v d)

end RawBackbone
-- END SHARED DEFINITIONS

namespace RawBackboneChallenge
open RawBackbone

/-- Theorem 1. -/
theorem optimal_display {T : Type*} (showing : T → Finset ℕ)
    (feasible : Finset ℕ → Prop) (score : Finset ℕ → ℕ)
    (sound : ∀ t, feasible (showing t))
    (exact_tree : ∀ I, feasible I → ∃ t, showing t = I) (tree : T) :
    Optimal (fun _ : T => True) (fun t => score (showing t)) tree ↔
      Optimal feasible score (showing tree) := by
  sorry

/-- Theorem 2. -/
theorem residual_extrema (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) :
    Cut r s t (low r s) ∧ Cut r s t (high r t) ∧
      ∀ C, Cut r s t C → low r s ⊆ C ∧ C ⊆ high r t := by
  sorry

/-- Theorem 2. -/
theorem always_picked (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) (L : Set ℕ) (v : ℕ) :
    (∀ C, Cut r s t C → picked L C v) ↔
      (v ∈ L ∧ r s v) ∨ (v ∉ L ∧ r v t) := by
  sorry

/-- Theorem 2. -/
theorem sometimes_picked (r : ℕ → ℕ → Prop) (s t : ℕ)
    (refl : ∀ u, r u u) (trans : ∀ {i j k}, r i j → r j k → r i k)
    (separated : ¬r s t) (L : Set ℕ) (v : ℕ) :
    (∃ C, Cut r s t C ∧ picked L C v) ↔
      (v ∈ L ∧ ¬r v t) ∨ (v ∉ L ∧ ¬r s v) := by
  sorry

/-- Theorem 3. -/
theorem branch_status {B F : Type*} (win : B → Prop) (localOpt : B → F → Prop)
    (globalOpt choose : F → Prop)
    (decomp : ∀ f, globalOpt f ↔ ∃ b, win b ∧ localOpt b f) :
    ((∀ f, globalOpt f → choose f) ↔ ∀ b, win b → ∀ f, localOpt b f → choose f) ∧
    ((∃ f, globalOpt f ∧ choose f) ↔ ∃ b, win b ∧ ∃ f, localOpt b f ∧ choose f) := by
  sorry

/-- Theorem 4. -/
theorem graph_patterns (bad : ℕ → ℕ → Prop) (symm : ∀ a b, bad a b → bad b a)
    (u v : ℕ) (different : u ≠ v) : fourPatterns bad u v ↔ bad u v := by
  sorry

/-- Theorem 5. -/
theorem gap_stability (bestIn bestOut newIn newOut budget : ℤ)
    (drift : bestIn - bestOut - (newIn - newOut) ≤ budget)
    (small : budget < bestIn - bestOut) : newOut < newIn := by
  sorry

end RawBackboneChallenge
