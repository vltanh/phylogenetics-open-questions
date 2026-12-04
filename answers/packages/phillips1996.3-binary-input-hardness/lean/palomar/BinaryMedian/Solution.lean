module

public import BinaryMedian.Main

@[expose] public section

namespace BinaryMedianChallenge

open BinaryMedian

/-- Theorem 3: a three-edge subdivision gives a colored instance with a known optimum shift. -/
theorem odd_subdivision {n m : ℕ} (g : Graph n m) :
    ∃ H : Graph (n+2*m) (3*m), ∃ color : Fin (n+2*m) → Fin 3,
      Colored H color ∧
      (∀ a b, adjacent H a b ↔ ∃ e j,
        replacedEdge g e j = (a,b) ∨ replacedEdge g e j = (b,a)) ∧
      independence H = independence g + m ∧
      (∀ I, independent H I → ∃ J, independent g J ∧ I.card ≤ J.card + m) := by
  exact BinaryMedian.odd_subdivision g

/-- Lemma 1: the padded inputs are binary, distinct, and have the required support counts. -/
theorem binary_completion {n m k : ℕ} (g : Graph n m) (hn : 0 < n)
    (hk : 3 ≤ k) (color : Fin n → Fin k) (proper : Colored g color) :
    ∃ P : Profile (Taxon g k) k, ∃ J, Realization g color P J := by
  exact BinaryMedian.binary_completion g hn hk color proper

/-- Lemma 2: a private prefix conflicts exactly with its earlier anchors. -/
theorem tail_conflicts {n m k : ℕ} (g : Graph n m) (z : Group n k)
    (j t : ℕ) (hj : 1 ≤ j ∧ j ≤ width g z) (ht : t ≤ width g z) :
    (¬ compatible (anchor g z t) (tail g z j)) ↔ t < j := by
  exact BinaryMedian.tail_conflicts g z j t hj ht

/-- Theorem 3: the core conflicts recover the edges of the colored graph. -/
theorem core_conflicts {n m k : ℕ} (g : Graph n m) (u v : Fin n) (different : u ≠ v) :
    (¬ compatible (core (k := k) g u) (core (k := k) g v)) ↔ adjacent g u v := by
  exact BinaryMedian.core_conflicts (k := k) g u v different

/-- Lemma 2: inserting anchors never lowers the score and strictly improves an unnormalized output. -/
theorem normalize {n m k : ℕ} (g : Graph n m) (hk : 3 ≤ k)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k) (J : Group n k → Finset (Cluster (Taxon g k)))
    (built : Realization g color P J) (C : Finset (Cluster (Taxon g k)))
    (hc : hierarchy C) (supported : C ⊆ candidates P) :
    hierarchy (normalized g C) ∧ normalized g C ⊆ candidates P ∧
    value P C ≤ value P (normalized g C) ∧
    (C ≠ normalized g C → value P C < value P (normalized g C)) := by
  exact BinaryMedian.normalize g hk color P J built C hc supported

/-- Theorem 3: the exact asymmetric median value equals the anchor baseline plus independent set. -/
theorem exact_value {n m k : ℕ} (g : Graph n m) (hk : 3 ≤ k)
    (color : Fin n → Fin k) (P : Profile (Taxon g k) k)
    (J : Group n k → Finset (Cluster (Taxon g k))) (built : Realization g color P J) :
    optimum P = anchorBase g k + independence g ∧
    (∀ C, hierarchy C → C ⊆ candidates P →
      ∃ I, independent g I ∧ value P C ≤ anchorBase g k + I.card) := by
  exact BinaryMedian.exact_value g hk color P J built

end BinaryMedianChallenge
