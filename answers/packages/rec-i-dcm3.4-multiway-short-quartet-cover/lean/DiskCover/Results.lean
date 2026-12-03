import DiskCover.Defs

open scoped BigOperators Classical

namespace DiskCover

theorem representative_stable {α : Type*} [LinearOrder α] (cost other : α → ℝ)
    (A C : Finset α) (x : α) (shift : ℝ)
    (hs : C ⊆ A) (hx : x ∈ C) (hbest : bestLeaf cost A x)
    (hshift : ∀ y ∈ C, other y = cost y + shift) :
    bestLeaf other C x := by
  sorry

theorem adjacent_short_quartets {α : Type*} [DecidableEq α]
    (a b c d e left right : α)
    (hdistinct : ({a, b, c, d, e} : Finset α).card = 5)
    (hleft : left ∈ ({a, b} : Finset α))
    (hright : right ∈ ({d, e} : Finset α)) :
    (({a, b, c, right} : Finset α) ∩ {left, c, d, e}).card = 3 := by
  sorry

theorem cut_side_intersection {n taxa : ℕ} (T : RootedBags n taxa)
    (connected : T.connectedOccurrences) (v : Fin n) (hv : v ≠ T.root) :
    ((Finset.univ.filter fun u => T.below v u).biUnion T.bag) ∩
      ((Finset.univ.filter fun u => ¬ T.below v u).biUnion T.bag) =
        T.boundary v := by
  sorry

theorem disk_reference_count {n taxa : ℕ} (T : RootedBags n taxa)
    (connected : T.connectedOccurrences) (covers : T.coversTaxa)
    (cuts : Finset (Fin n)) (hroot : T.root ∉ cuts) :
    (∑ r ∈ T.tops cuts, (T.disk cuts r).card) =
      taxa + ∑ v ∈ cuts, (T.boundary v).card := by
  sorry

theorem overlap_bound {n taxa : ℕ} (T : RootedBags n taxa)
    (connected : T.connectedOccurrences) (covers : T.coversTaxa)
    (cuts : Finset (Fin n)) (hroot : T.root ∉ cuts)
    (hsize : ∀ v ∈ cuts, (T.boundary v).card ≤ 3) :
    (∑ r ∈ T.tops cuts, (T.disk cuts r).card) ≤
      taxa + 3 * ((T.tops cuts).card - 1) := by
  sorry

theorem optimal_greedy_partition {n taxa : ℕ} (T : RootedBags n taxa)
    (connected : T.connectedOccurrences) (cap : ℕ)
    (hdegree : ∀ u, (T.children u).length ≤ 2)
    (hcap : ∀ u, (T.bag u).card ≤ cap) :
    T.feasible cap (T.greedyCuts cap) ∧
      ∀ cuts, T.feasible cap cuts →
        (T.tops (T.greedyCuts cap)).card ≤ (T.tops cuts).card := by
  sorry

theorem every_bag_retained {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) (v : Fin n) :
    ∃ r ∈ T.tops cuts, T.bag v ⊆ T.disk cuts r := by
  sorry

theorem minimum_number_of_disks_from_cap {n taxa : ℕ} (T : RootedBags n taxa)
    (covers : T.coversTaxa) (cap : ℕ)
    (cuts : Finset (Fin n)) (hfit : T.feasible cap cuts) :
    taxa ≤ cap * (T.tops cuts).card := by
  sorry

end DiskCover
