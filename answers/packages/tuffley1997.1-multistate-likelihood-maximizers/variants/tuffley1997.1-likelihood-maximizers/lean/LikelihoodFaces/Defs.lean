module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
Exact definitions for the uniform component-colouring model. Edge labels may
describe any finite undirected graph; phylogenetic trees are a special case.
Only connected components meeting the observed vertices are counted.
-/
namespace LikelihoodFaces
open scoped BigOperators
noncomputable section

structure Data (V E : Type*) (r : ℕ) where
  ends : E → V × V
  observed : Finset V
  state : V → Fin r

variable {V E : Type*} {r : ℕ} [Fintype E] [DecidableEq E]

def cutGraph (d : Data V E r) (C : Finset E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, e ∉ C ∧
    ((d.ends e).1 = u ∧ (d.ends e).2 = v ∨
     (d.ends e).1 = v ∧ (d.ends e).2 = u)
  symm := by
    constructor
    rintro u v ⟨hne, e, he, h | h⟩
    · exact ⟨hne.symm, e, he, Or.inr h⟩
    · exact ⟨hne.symm, e, he, Or.inl h⟩
  loopless := by constructor; intro u; simp

def Valid (d : Data V E r) (C : Finset E) : Prop :=
  ∀ u ∈ d.observed, ∀ v ∈ d.observed,
    (cutGraph d C).Reachable u v → d.state u = d.state v

noncomputable def componentCount (d : Data V E r) (C : Finset E) : ℕ := by
  classical
  exact (d.observed.image (cutGraph d C).connectedComponentMk).card

def Admissible (q : E → ℝ) : Prop := ∀ e, 0 ≤ q e ∧ q e ≤ 1

def weight (q : E → ℝ) (C : Finset E) : ℝ :=
  (∏ e ∈ C, q e) * ∏ e ∈ Finset.univ \ C, (1 - q e)

noncomputable def coefficient (d : Data V E r) (a : ℝ) (C : Finset E) : ℝ := by
  classical
  exact if Valid d C then a ^ componentCount d C else 0

noncomputable def likelihood (d : Data V E r) (a : ℝ) (q : E → ℝ) : ℝ :=
  ∑ C : Finset E, weight q C * coefficient d a C

noncomputable def saturated (q : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => q e = 1)

noncomputable def positive (q : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => 0 < q e)

def endpoint (C : Finset E) : E → ℝ := fun e => if e ∈ C then 1 else 0

def Maximizes (d : Data V E r) (a : ℝ) (q : E → ℝ) : Prop :=
  Admissible q ∧ ∀ q', Admissible q' → likelihood d a q' ≤ likelihood d a q

end
end LikelihoodFaces
