import TrivialAlignment.Defs

noncomputable section
open scoped BigOperators List Classical

namespace TrivialAlignment

/-- A labelling of partition components fits every observed row of the column. -/
def ColumnCompatible {n : ℕ} {α κ : Type*}
    (component : Fin (n + 1) → κ) (c : Column n α) (state : κ → α) : Prop :=
  ∀ i, c i = none ∨ c i = some (state (component i))

/-- The observations in one component allow this component state. -/
def componentAllows {n : ℕ} {α κ : Type*}
    (component : Fin (n + 1) → κ) (c : Column n α) (k : κ) (a : α) : Prop :=
  ∀ i, component i = k → c i = none ∨ c i = some a

/-- Marginal mass of the observations belonging to one iid-labelled component. -/
def componentFactor {n : ℕ} {α κ : Type*} [Fintype α]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α) (k : κ) : ℝ := by
  classical
  exact ∑ a, if componentAllows component c k a then π a else 0

/-- Components that contain at least one observed, nonmissing row. -/
def observedComponents {n : ℕ} {α κ : Type*} [Fintype κ]
    (component : Fin (n + 1) → κ) (c : Column n α) : Finset κ := by
  classical
  exact Finset.univ.filter (fun k => ∃ i a, component i = k ∧ c i = some a)

/-- Actual finite iid partition experiment: independently assign each component
a state with mass π, and sum the weights of all compatible assignments. -/
def partitionMass {n : ℕ} {α κ : Type*} [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α) : ℝ := by
  classical
  exact ∑ state : κ → α,
    if ColumnCompatible component c state then ∏ k, π (state k) else 0

/-- A finite mixture of actual iid-labelled partition experiments. -/
def forestMixture {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : H → ℝ)
    (component : H → Fin (n + 1) → κ) (c : Column n α) : ℝ :=
  ∑ h, weight h * partitionMass π (component h) c

end TrivialAlignment
