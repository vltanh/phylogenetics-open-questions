module
public import CladeTriplets.Results
public section
namespace CladeTripletsChallenge
open Finset
open scoped Classical BigOperators
open CladeTriplets

/-- Lemma 1, dense edge-strip expression for equal resolved triples. -/
theorem same_dense {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) =
      ∑ U ∈ edges T, ∑ V ∈ edges S, strips T S w U V := by
  exact CladeTriplets.same_dense T S w

/-- Lemma 1, differently resolved triples use only crossing edges. -/
theorem opposite_sparse {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) = sparseOpp T S w := by
  exact CladeTriplets.opposite_sparse T S w

/-- Theorem 2, telescoping intersection chains and equal-clade subtraction. -/
theorem same_sparse {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ 0 ∧ i = j) = sparseSame T S w := by
  exact CladeTriplets.same_sparse T S w

/-- Lemma 3, additive moment decomposition at a retained incidence. -/
theorem child_moments {n : ℕ} (T S : Tree n) (w : Fin n → ℚ)
    (U V : Clade n) (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) (hc : crosses U V) :
    quantity w (U ∩ V) =
      (∑ H ∈ (children T U).filter (fun H => cover S H ⊆ V), quantity w H) +
      ∑ H ∈ (children T U).filter (fun H => crosses H V), quantity w (H ∩ V) := by
  exact CladeTriplets.child_moments T S w U V hu hv hc

/-- Lemma 3, Lafond child/path characterization with complete clade families. -/
theorem carried_or_path {n : ℕ} (T S : Tree n) (U V : Clade n)
    (hu : U ∈ T.nodes) (hv : V ∈ S.nodes) :
    crosses U V ↔ V ⊂ cover S U ∧ ¬ cover T V ⊆ U ∧
      (V ∈ paths T S U ∨ ∃ H ∈ children T U, crosses H V) := by
  exact CladeTriplets.carried_or_path T S U V hu hv

/-- Lemma 3, total path-vertex incidence bound for marked path unions. -/
theorem path_work {n : ℕ} (T S : Tree n) :
    (∑ U ∈ T.nodes, (paths T S U).card) ≤ edgeCount T S + 2*S.nodes.card := by
  exact CladeTriplets.path_work T S

/-- Theorem 4, exact sparse evaluation of all unequal shapes. -/
theorem sparse_distance {n : ℕ} (T S : Tree n) (w : Fin n → ℚ) :
    tripleWeight T S w (fun i j => i ≠ j) =
      resolved T w + resolved S w - 2*sparseSame T S w - sparseOpp T S w := by
  exact CladeTriplets.sparse_distance T S w

/-- Proposition 5, appended deepest taxon gives the inversion difference. -/
theorem inversion_reduction (n : ℕ) (rank : ℕ → ℕ)
    (hbound : ∀ a < n, rank a < n)
    (hinj : Set.InjOn rank {a | a < n}) :
    catDist (n+1) (fun a => if a = n then n else rank a) =
      catDist n rank + inversions n rank := by
  exact CladeTriplets.inversion_reduction n rank hbound hinj

end CladeTripletsChallenge
