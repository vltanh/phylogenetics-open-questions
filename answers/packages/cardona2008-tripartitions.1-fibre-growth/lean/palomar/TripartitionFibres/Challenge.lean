module

public import Mathlib.Data.Nat.Sqrt
public import TripartitionFibres.MatchingDefs
public import TripartitionFibres.Weights
public import TripartitionFibres.StageModel

set_option autoImplicit false

@[expose] public section

namespace TripartitionFibresChallenge

open Finset Layers
open scoped Classical

theorem multiset_reach {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (e : G.multiplicity = H.multiplicity) :
    ∃ f : G.Vertex ≃ H.Vertex, f G.root = H.root ∧
      (∀ i, f (G.leaf i) = H.leaf i) ∧
      (∀ u v, G.reaches u v ↔ H.reaches (f u) (f v)) ∧
      ∀ u, G.inDegree u = H.inDegree (f u) ∧ G.profile u = H.profile (f u) := by
  sorry

theorem permanent_formula {n : ℕ} (G : Network n) (h : G.treeChildBinary) :
    IsGreatest {m : ℕ | ∃ H : Fin m → Network n,
      (∀ i, (H i).treeChildBinary ∧ G.multiplicity = (H i).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (H i) (H j)} G.matchings.card := by
  sorry

theorem common_multiset_upper_bound {n m : ℕ} (hn : 2 ≤ n)
    (G : Fin m → Network n) (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).multiplicity = (G j).multiplicity)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ (n - 2).factorial := by
  sorry

theorem completions_distinct {k : ℕ} (hk : 0 < k) :
    (∀ p : Equiv.Perm (Option (Fin k)),
      (completion p).treeChildBinary ∧ ReachIso (completion p) (reduction k)) ∧
    (∀ p q : Equiv.Perm (Option (Fin k)), ArcIso (completion p) (completion q) ↔ p = q) := by
  sorry

theorem all_completions {k : ℕ} (hk : 0 < k) (G : Network (k + 2))
    (hG : G.treeChildBinary) :
    ReachIso G (reduction k) ↔
      ∃! p : Equiv.Perm (Option (Fin k)), ArcIso G (completion p) := by
  sorry

theorem completion_fibre {k : ℕ} (hk : 0 < k)
    (p : Equiv.Perm (Option (Fin k))) :
    ((completion p).support =
        (completion (Equiv.refl (Option (Fin k)))).support ↔ p none = none) ∧
    ((completion p).multiplicity =
        (completion (Equiv.refl (Option (Fin k)))).multiplicity ↔ p none = none) := by
  sorry

theorem factorial_common_multiset (k : ℕ) (hk : 0 < k) :
    ∃ G : Fin k.factorial → Network (k + 2),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem exact_multiset {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {m : ℕ | ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)} (n-2).factorial := by
  sorry

theorem common_support_odd_bound {n m : ℕ} (G : Fin m → Network n)
    (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).support = (G j).support)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ ∏ i ∈ range (n - 1), (2 * i + 1) := by
  sorry

theorem common_support_upper_bound {n m : ℕ} (hn : 3 ≤ n)
    (G : Fin m → Network n)
    (hG : ∀ i, (G i).treeChildBinary)
    (common : ∀ i j, (G i).support = (G j).support)
    (distinct : ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j)) :
    m ≤ 2 ^ (8 * n) * (4 * n) ^ (n - 1) := by
  sorry

theorem layer_product (b : List ℕ) (hn : 0 < width b) :
    ∃ G : Fin (volume b) → Network (width b+1),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem common_support_lower {n : ℕ} (hn : 0 < n) :
    ∃ r, oddProduct n ≤ r * (2*n+1)^(2*Nat.sqrt n+1) ∧
      ∃ G : Fin r → Network (n+1),
      (∀ i, (G i).treeChildBinary) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem path_weight_max {n : ℕ} (G : Network n) (h : G.Valid)
    (u v : G.Vertex) (hr : G.reaches u v) :
    IsGreatest {a : ℕ | ∃ p, G.path u v p ∧ (G.onPath p).card = a} (G.weight u v) := by
  sorry

theorem weighted_multisets {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (flag : Bool) :
    G.detailMultiplicity flag = H.detailMultiplicity flag ↔
    G.multiplicity = H.multiplicity := by
  sorry

theorem weighted_sets {n : ℕ} (G H : Network n) (h : G.treeChildBinary)
    (t : H.treeChildBinary) (flag : Bool) :
    G.detailSet flag = H.detailSet flag ↔ G.support = H.support := by
  sorry

theorem support_on_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem infinite_common_support {n : ℕ} (hn : 4 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).support = (G j).support) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem multiset_on_three {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem unbounded_multiset_fibres {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i j, (G i).multiplicity = (G j).multiplicity) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem weighted_infinite {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : ℕ → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ flag i j, (G i).detailSet flag = (G j).detailSet flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem weighted_unbounded {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    ∃ G : Fin m → Network n,
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ flag i j, (G i).detailMultiplicity flag = (G j).detailMultiplicity flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

theorem arbitrary_growth (k m : ℕ) :
    ∃ r, (k+1)^m ≤ (k+m+2)^(k+1) * r ∧
      ∃ G : Fin r → Network (k+2),
      (∀ i, (G i).treeChildArbitraryIndegree) ∧
      (∀ i, @Fintype.card (G i).Vertex (G i).verticesFinite = m + 4*k+5) ∧
      (∀ flag i j, (G i).detailMultiplicity flag = (G j).detailMultiplicity flag) ∧
      ∀ i j, i ≠ j → ¬ ArcIso (G i) (G j) := by
  sorry

end TripartitionFibresChallenge
