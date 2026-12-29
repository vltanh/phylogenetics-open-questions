module

public import TransferObservations.Main

@[expose] public section

namespace TransferObservationsChallenge

open TransferObservations
/-- Lemma 1, exact internal split length or zero outside the tree. -/
theorem indexExact {α : Type*} [DecidableEq α] [Fintype α]
    (a : α) (T : SplitTree a) (A : Split α)
    (valid : Valid a A) (proper : Internal A) :
    index (treeDistance T) A = if A ∈ T.edges then T.weight A else 0 := by
  exact TransferObservations.indexExact a T A valid proper

/-- Lemma 1, uniform perturbation bound for the signed index. -/
theorem indexPerturbation {α : Type*} [DecidableEq α] [Fintype α]
    (D d : Distance α) (A : Split α) (ξ : ℝ) (proper : Internal A)
    (close : ∀ x y, |D x y - d x y| < ξ) :
    |index D A - index d A| < 2 * ξ := by
  exact TransferObservations.indexPerturbation D d A ξ proper close

/-- Theorem 2, a certified contraction with an edge-radius candidate tree. -/
theorem retainLong {α : Type*} [DecidableEq α] [Fintype α]
    (a : α) (T R : SplitTree a) (D : Distance α) (ξ : ℝ) (positive : 0 < ξ)
    (close : ∀ x y, |D x y - treeDistance T x y| < ξ)
    (edgeRadius : ∀ A ∈ T.edges, Internal A → 4 * ξ < T.weight A → A ∈ R.edges) :
    retain D ξ R.edges ⊆ T.edges ∧
      ∀ A ∈ T.edges, Internal A → 4 * ξ < T.weight A → A ∈ retain D ξ R.edges := by
  exact TransferObservations.retainLong a T R D ξ positive close edgeRadius

/-- Theorem 3's analytic JC step, from mismatch-frequency accuracy
to the uniform distance radius. -/
theorem jcClose (p ph z ξ : ℝ)
    (positive : 0 < ξ) (fid : 0 < z) (low : z ≤ 1 - (4/3) * p)
    (err : |ph - p| ≤ z * min 1 ξ / 4) :
    0 < 1 - (4/3) * ph ∧ |jcDistance ph - jcDistance p| < ξ := by
  exact TransferObservations.jcClose p ph z ξ positive fid low err

/-- Theorem 4, the most recent transfer selects a quartet resolution
for any history in the terminal window. -/
theorem firstTransfer (i : Quartet) (events : List (Taxon × Taxon))
    (valid : ∀ e ∈ events, e.1 ≠ e.2) :
    ∃ G : Gene, terminalOutput i events = some G ∧
      ∀ j : Quartet, displayed G j ↔
        j = (match events with
             | [] => i
             | first :: _ => pairGroup {first.1, first.2}) := by
  exact TransferObservations.firstTransfer i events valid

/-- Theorem 4, characterize the probability region after choosing
an unknown distribution of transfer groups. -/
theorem attainable (q : ℝ) (i : Quartet) (p : Quartet → ℝ)
    (positive : 0 < q) (small : q < 1) :
    (∃ g : Quartet → ℝ, ProbVec g ∧ quartetMix q i g = p) ↔
      ProbVec p ∧ q ≤ p i := by
  exact TransferObservations.attainable q i p positive small

/-- Theorem 4, exact two- and three-way collisions in the observable law. -/
theorem thresholds (q : ℝ) (positive : 0 < q) (small : q < 1) :
    ((∃ (p : Quartet → ℝ) (i j : Quartet), i ≠ j ∧ ProbVec p ∧
        q ≤ p i ∧ q ≤ p j) ↔ q ≤ 1/2) ∧
    ((∃ p : Quartet → ℝ, ProbVec p ∧ ∀ i, q ≤ p i) ↔ q ≤ 1/3) := by
  exact TransferObservations.thresholds q positive small

end TransferObservationsChallenge
