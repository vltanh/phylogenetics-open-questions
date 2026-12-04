module

public import FiveBinaryMedian.Main

@[expose] public section

namespace FiveBinaryMedianChallenge

open FiveBinaryMedian

/-- Lemma 1 and equation (1): five-edge replacement and its fixed disjoint-position cover. -/
theorem odd_subdivision {n m : ℕ} (g : Graph n m) :
    ∃ H : Graph (n+4*m) (5*m),
      (∀ a b, adjacent H a b ↔ ∃ e j,
        replacedEdge g e j = (a,b) ∨ replacedEdge g e j = (b,a)) ∧
      independence H = independence g + 2*m ∧
      (∀ a, (vertexPositions (n := n) (m := m) a).card = 2) ∧
      (∀ a b, adjacent H a b → Disjoint (vertexPositions (n := n) (m := m) a) (vertexPositions (n := n) (m := m) b)) := by
  exact FiveBinaryMedian.odd_subdivision g

/-- Lemma 2: the binary profile realizes weights two and one with bounded residual occurrence count. -/
theorem binary_completion {n m L k : ℕ} (g : Graph n m) (hn : 0 < n)
    (hk : 5 ≤ k) (hL : k ≤ L) (slots : Fin n → Finset (Fin k))
    (pairs : ∀ v, (slots v).card = 2)
    (disjoint : ∀ u v, adjacent g u v → Disjoint (slots u) (slots v)) :
    ∃ P : Profile (Taxon n m L) k, realizes g slots P := by
  exact FiveBinaryMedian.binary_completion g hn hk hL slots pairs disjoint

/-- Theorem 3: the active clades encode exactly the original conflict relation. -/
theorem active_conflicts {n m L : ℕ} (g : Graph n m) (u v : Fin n) (hne : u ≠ v)
    (i j : ℕ) (hi : 1 ≤ i ∧ i < L) (hj : 1 ≤ j ∧ j < L) :
    ¬ compatible (active g u i : Cluster (Taxon n m L)) (active g v j) ↔ adjacent g u v := by
  exact FiveBinaryMedian.active_conflicts g u v hne i j hi hj

/-- Theorem 3: restriction to one marker plus its block bounds the local families. -/
theorem local_restriction_bound {n m L k : ℕ} (g : Graph n m) (hL : k ≤ L) (hk : 5 ≤ k)
    (slots : Fin n → Finset (Fin k)) (v : Fin n)
    (C : Finset (Cluster (Taxon n m L))) (hC : hierarchy C)
    (local : C ⊆ activeBank g v ∪
      ((Finset.univ \ slots v).biUnion fun i => privateBank v i.val)) :
    C.card ≤ L-1 ∧ (Disjoint C (activeBank g v) → C.card ≤ L-2) := by
  exact FiveBinaryMedian.local_restriction_bound g hL hk slots v C hC local

/-- Theorem 3: an independent-set score interval and its exact threshold extraction. -/
theorem amplified_optimum {n m L k : ℕ} (g : Graph n m) (hn : 0 < n)
    (hk : 5 ≤ k) (hL : k ≤ L) (slots : Fin n → Finset (Fin k))
    (pairs : ∀ v, (slots v).card = 2)
    (disjoint : ∀ u v, adjacent g u v → Disjoint (slots u) (slots v))
    (P : Profile (Taxon n m L) k) (hP : realizes g slots P)
    (amp : k*(3*n+m) < L) :
    n*(L-2) + L*independence g ≤ optimum P ∧
    optimum P ≤ n*(L-2) + L*independence g + k*(3*n+m) ∧
    (optimum P - n*(L-2)) / L = independence g := by
  exact FiveBinaryMedian.amplified_optimum g hn hk hL slots pairs disjoint P hP amp

/-- Theorem 4: the residual error can be absorbed into half of any nonzero integer gap. -/
theorem residual_gap (gap width residual scoreOpt score : ℕ)
    (large : 2*residual < width)
    (fit : width*gap + score ≤ scoreOpt + residual)
    (reasonable : score ≤ scoreOpt) :
    width*gap ≤ 2*(scoreOpt-score) := by
  exact FiveBinaryMedian.residual_gap gap width residual scoreOpt score large fit reasonable

end FiveBinaryMedianChallenge
