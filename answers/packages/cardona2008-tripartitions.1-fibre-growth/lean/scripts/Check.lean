import TripartitionFibres.Solution

set_option autoImplicit false

namespace TripartitionFibresChallenge

open Finset Layers
open scoped Classical

example {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (e : G.multiplicity = H.multiplicity) :
    ∃ f : G.Vertex ≃ H.Vertex, f G.root = H.root ∧
      (∀ i, f (G.leaf i) = H.leaf i) ∧
      (∀ u v, G.reaches u v ↔ H.reaches (f u) (f v)) ∧
      ∀ u, G.inDegree u = H.inDegree (f u) ∧ G.profile u = H.profile (f u) := by
  exact TripartitionFibresChallenge.multiset_reach G H h t e

example {n : ℕ} (G : Network n) (h : G.treeChildBinary) :
    IsGreatest {m : ℕ | ∃ H : Fin m → Network n,
      (∀ i, (H i).treeChildBinary ∧ G.multiplicity = (H i).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (H i) (H j)} G.matchings.card := by
  exact TripartitionFibresChallenge.permanent_formula G h

example {n m : ℕ} (hn : 2 ≤ n)
    (G : Fin m → Network n) (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).multiplicity = (G j).multiplicity)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ (n - 2).factorial := by
  exact TripartitionFibresChallenge.common_multiset_upper_bound hn G hG common distinct

example {k : ℕ} (hk : 0 < k) :
    (∀ p : Equiv.Perm (Option (Fin k)),
      (completion p).treeChildBinary ∧ ReachIso (completion p) (reduction k)) ∧
    (∀ p q : Equiv.Perm (Option (Fin k)), ArcIso (completion p) (completion q) ↔ p = q) := by
  exact TripartitionFibresChallenge.completions_distinct hk

example {k : ℕ} (hk : 0 < k) (G : Network (k + 2))
    (hG : G.treeChildBinary) :
    ReachIso G (reduction k) ↔
      ∃! p : Equiv.Perm (Option (Fin k)), ArcIso G (completion p) := by
  exact TripartitionFibresChallenge.all_completions hk G hG

example {k : ℕ} (hk : 0 < k)
    (p : Equiv.Perm (Option (Fin k))) :
    ((completion p).support =
        (completion (Equiv.refl (Option (Fin k)))).support ↔ p none = none) ∧
    ((completion p).multiplicity =
        (completion (Equiv.refl (Option (Fin k)))).multiplicity ↔ p none = none) := by
  exact TripartitionFibresChallenge.completion_fibre hk p

example (k : ℕ) (hk : 0 < k) :
    ∃ G : Fin k.factorial → Network (k + 2),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.factorial_common_multiset k hk

example {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {m : ℕ | ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)} (n-2).factorial := by
  exact TripartitionFibresChallenge.exact_multiset hn

example {n m : ℕ} (G : Fin m → Network n)
    (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).support = (G j).support)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ ∏ i ∈ range (n - 1), (2 * i + 1) := by
  exact TripartitionFibresChallenge.common_support_odd_bound G hG common distinct

example {n m : ℕ} (hn : 3 ≤ n)
    (G : Fin m → Network n)
    (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).support = (G j).support)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ 2 ^ (8 * n) * (4 * n) ^ (n - 1) := by
  exact TripartitionFibresChallenge.common_support_upper_bound hn G hG common distinct

example (b : List ℕ) (hn : 0 < width b) :
    ∃ G : Fin (volume b) → Network (width b+1),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.layer_product b hn

example {n : ℕ} (hn : 0 < n) :
    ∃ r, oddProduct n ≤ r * (2*n+1)^(2*Nat.sqrt n+1) ∧
      ∃ G : Fin r → Network (n+1),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.common_support_lower hn

example {n : ℕ} (G : Network n) (h : G.Valid)
    (u v : G.Vertex) (hr : G.reaches u v) :
    IsGreatest {a : ℕ | ∃ p, G.path u v p ∧ (G.onPath p).card = a} (G.weight u v) := by
  exact TripartitionFibresChallenge.path_weight_max G h u v hr

example {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (flag : Bool) :
    G.detailMultiplicity flag = H.detailMultiplicity flag ↔
    G.multiplicity = H.multiplicity := by
  exact TripartitionFibresChallenge.weighted_multisets G H h t flag

example {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (flag : Bool) :
    G.detailSet flag = H.detailSet flag ↔ G.support = H.support := by
  exact TripartitionFibresChallenge.weighted_sets G H h t flag

example {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.support_on_two hn

example {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.infinite_common_support hn

example {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.multiset_on_three hn m

example {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.unbounded_multiset_fibres hn m

example {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ flag i j, (G i).detailSet flag = (G j).detailSet flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.weighted_infinite hn

example {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ flag i j, (G i).detailMultiplicity flag = (G j).detailMultiplicity flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.weighted_unbounded hn m

example (k m : ℕ) :
    ∃ r, (k+1)^m ≤ (k+m+2)^(k+1) * r ∧
      ∃ G : Fin r → Network (k+2),
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i, @Fintype.card (G i).Vertex (G i).verticesFinite = m + 4*k+5) ∧
      (∀ flag i j, (G i).detailMultiplicity flag = (G j).detailMultiplicity flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  exact TripartitionFibresChallenge.arbitrary_growth k m

end TripartitionFibresChallenge
