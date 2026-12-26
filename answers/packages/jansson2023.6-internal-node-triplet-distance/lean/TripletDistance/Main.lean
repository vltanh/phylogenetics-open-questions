import TripletDistance.Sparse
import TripletDistance.Compression
import TripletDistance.Weights

namespace TripletDistance
open scoped BigOperators
variable {L I J : Type*} [Fintype L] [Fintype I] [Fintype J]
  [DecidableEq L] [DecidableEq I] [DecidableEq J]

def sharedDense2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, densePair2 w C D (K u) (H v) (C u) (D v) *
    mass w (Finset.univ \ (C u ∪ D v))

def sharedSparse2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, sparsePair2 w C D (K u) (H v) (C u) (D v) *
    mass w (Finset.univ \ (C u ∪ D v))

def mixedDense2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, denseMixed2 w C D (K u) (H v) (C u) (D v)

def mixedSparse2 (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) : ℚ :=
  ∑ u, ∑ v, sparseMixed2 w C D (K u) (H v) (C u) (D v)

theorem shared_total_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L) :
    sharedDense2 w C D K H = sharedSparse2 w C D K H := by
  simp only [sharedDense2, sharedSparse2, pair2_sparse]

theorem mixed_total_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L)
    (hC : ∀ u a, a ∈ (K u).internal → C a ⊆ C u) :
    mixedDense2 w C D K H = mixedSparse2 w C D K H := by
  unfold mixedDense2 mixedSparse2
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  exact mixed2_sparse w C D (K u) (H v) (C u) (D v) (hC u)

/-- The exact parametric-distance expression from the published decomposition
is preserved, for every penalty and every finite weighted input cluster system. -/
theorem parametric_sparse (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : I → ChildSet I L) (H : J → ChildSet J L)
    (hC : ∀ u a, a ∈ (K u).internal → C a ⊆ C u)
    (hD : ∀ v b, b ∈ (H v).internal → D b ⊆ D v)
    (resolvedFirst2 penalty : ℚ) :
    resolvedFirst2 - sharedDense2 w C D K H +
        (penalty - 1) * mixedDense2 w C D K H +
        penalty * mixedDense2 w D C H K =
    resolvedFirst2 - sharedSparse2 w C D K H +
        (penalty - 1) * mixedSparse2 w C D K H +
        penalty * mixedSparse2 w D C H K := by
  rw [shared_total_sparse, mixed_total_sparse w C D K H hC,
    mixed_total_sparse w D C H K hD]

theorem all_three_passes_bound (root1 : I) (root2 : J)
    (p : I → I) (q : J → J) :
    3 * loopCharge (fun u => (internalChildren root1 p u).card)
      (fun v => (internalChildren root2 q v).card) ≤
      12 * Fintype.card I * Fintype.card J := by
  have h := internal_loop_bound root1 root2 p q
  calc
    _ ≤ 3 * (4 * Fintype.card I * Fintype.card J) := Nat.mul_le_mul_left 3 h
    _ = _ := by ring

end TripletDistance
