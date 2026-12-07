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

theorem child_union_growth {n taxa : ℕ} (T : RootedBags n taxa)
    (connected : T.connectedOccurrences) (v : Fin n)
    (left right : Finset (Fin n)) (vl : v ∈ left) (pr : T.parent v ∈ right)
    (leftSide : ∀ u ∈ left, T.below v u) (rightSide : ∀ u ∈ right, ¬T.below v u) :
    ((left.biUnion T.bag) ∪ (right.biUnion T.bag)).card =
      (right.biUnion T.bag).card + ((left.biUnion T.bag).card - (T.boundary v).card) := by
  sorry

theorem child_option_dominance (bestClosed bestOpen oldClosed oldOpen shared : ℕ)
    (oldCut : Bool) (count : bestClosed ≤ oldClosed)
    (tie : bestClosed = oldClosed → bestOpen ≤ oldOpen) :
    let bestCut := oldCut || decide (bestClosed < oldClosed)
    (bestClosed + (if bestCut then 1 else 0)) ≤ oldClosed + (if oldCut then 1 else 0) ∧
      (if bestCut then 0 else bestOpen - shared) ≤ (if oldCut then 0 else oldOpen - shared) := by
  sorry

theorem two_child_greedy {α : Type*} [DecidableEq α]
    (cap base a b : ℕ) (x y : α) (ne : x ≠ y) (hcap : base ≤ cap) :
    let occupied (cut : Finset α) := base + (if x ∈ cut then 0 else a) + (if y ∈ cut then 0 else b)
    let chosen := chooseCuts cap base [(a, x), (b, y)]
    occupied chosen ≤ cap ∧
      ∀ cut : Finset α, cut ⊆ {x,y} → occupied cut ≤ cap →
        chosen.card ≤ cut.card ∧ (chosen.card = cut.card → occupied chosen ≤ occupied cut) := by
  sorry

theorem disk_component_count {n taxa : ℕ} (T : RootedBags n taxa)
    (cuts : Finset (Fin n)) (hroot : T.root ∉ cuts) :
    (T.tops cuts).card = cuts.card + 1 := by
  sorry

theorem overlap_bound_from_count {I : Type*} [Fintype I] (cut : Finset I)
    (refs total disks : ℕ) (shared : I → ℕ)
    (hcount : refs = total + ∑ v ∈ cut, shared v) (htops : disks = cut.card + 1)
    (hshared : ∀ v ∈ cut, shared v ≤ 3) :
    refs ≤ total + 3 * (disks - 1) := by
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
