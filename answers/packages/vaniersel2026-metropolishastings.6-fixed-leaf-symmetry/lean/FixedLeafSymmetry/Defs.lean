import Mathlib

open scoped BigOperators

namespace FixedLeafSymmetry

variable {V : Type*} {A B : Type*}

def treeCount (n r : ℕ) := n + r - 1

def arcCount (n r : ℕ) := 2 * n + 3 * r - 1

noncomputable def weightSum [Fintype V] (autOrder : V → ℕ) : ℚ :=
  ∑ v, (1 : ℚ) / (autOrder v : ℚ)

noncomputable def markedWeightSum [Fintype V] (autOrder marks : V → ℕ) : ℚ :=
  ∑ v, (marks v : ℚ) / (autOrder v : ℚ)

noncomputable def arcMultiplicities (m c : ℕ) : Finset (Fin m → Fin (c + 1)) := by
  classical
  exact Finset.univ.filter fun h => (∑ i, (h i).val) = c

end FixedLeafSymmetry
