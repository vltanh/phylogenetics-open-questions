module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace WeightedCycleOrientation
variable {I V : Type*}

noncomputable def histogram [Fintype I] [DecidableEq V]
    (rep : I → V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => rep i = v).card

def Realizes [Fintype I] [DecidableEq V]
    (cycles : I → Finset V) (weight : V → ℕ) (rep : I → V) : Prop :=
  (∀ i, rep i ∈ cycles i) ∧ ∀ v, histogram rep v = weight v

def IsProfile [Fintype I] [DecidableEq V]
    (cycles : I → Finset V) (capacity weight : V → ℕ) : Prop :=
  (∀ v, weight v ≤ capacity v) ∧ ∃ rep : I → V, Realizes cycles weight rep

noncomputable def profileSet [Fintype I] [DecidableEq I] [Fintype V]
    [DecidableEq V] (cycles : I → Finset V) (capacity : V → ℕ) :
    Finset (V → Fin (Fintype.card I + 1)) := by
  classical
  exact Finset.univ.filter fun p => IsProfile cycles capacity (fun v => (p v).val)

def PrefixFlow [Fintype I] [Fintype V] [DecidableEq V]
    (cycles : I → Finset V) (capacity demand : V → ℕ) (fixed : Finset V)
    (remaining : ℕ) (rep : I → V) : Prop :=
  (∀ i, rep i ∈ cycles i) ∧
  (∀ v ∈ fixed, histogram rep v = demand v) ∧
  (∀ v ∉ fixed, histogram rep v ≤ capacity v) ∧
  (∑ v ∈ Finset.univ \ fixed, histogram rep v) = remaining

end WeightedCycleOrientation
