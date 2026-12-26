module
public import CladeTriplets.Defs
public section

namespace CladeTriplets
open Finset
open scoped Classical BigOperators

/-- Choose the edge at the three-way LCA in each tree. -/
theorem same_dense {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) =
      ∑ U ∈ edges T, ∑ V ∈ edges S, strips T S w U V := by
  sorry

theorem opposite_sparse {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) = sparseOpp T S w := by
  sorry

theorem same_sparse {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) = sparseSame T S w := by
  sorry

theorem child_moments {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) (hc : crosses U V) :
    quantity w (U ∩ V) =
      (∑ H ∈ (children T U).filter (fun H => cover S H ⊆ V), quantity w H) +
      ∑ H ∈ (children T U).filter (fun H => crosses H V), quantity w (H ∩ V) := by
  sorry

theorem carried_or_path {n : ℕ} (T S : Tree n) (U V : Clade n)
    (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) :
    crosses U V ↔ V ⊂ cover S U ∧ ¬ cover T V ⊆ U ∧
      (V ∈ paths T S U ∨ ∃ H ∈ children T U, crosses H V) := by
  sorry

theorem path_work {n : ℕ} (T S : Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + 2*S.nodes.card := by
  sorry

theorem sparse_distance {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      resolved T w + resolved S w - 2*sparseSame T S w - sparseOpp T S w := by
  sorry

theorem inversion_reduction (n : ℕ) (rank : ℕ → ℕ)
    (hbound : ∀ a < n, rank a < n)
    (hinj : Set.InjOn rank {a | a < n}) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank := by
  sorry

end CladeTriplets
