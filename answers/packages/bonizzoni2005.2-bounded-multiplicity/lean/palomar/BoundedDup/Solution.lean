import BoundedDup.Main

open BoundedDup

namespace BoundedDupChallenge

theorem rootImage_greatest_prefix {α : Type*} (loc : α → Path) (g : BoundedDup.Tree α) (p : Path) :
    Prefix p (rootImage loc g) ↔ ∀ a ∈ leaves g, Prefix p (loc a) := by
  exact BoundedDup.rootImage_greatest_prefix loc g p

theorem shared_label_forces_duplication {α : Type*} (loc : α → Path)
    (l r : BoundedDup.Tree α) (a : α) (hl : a ∈ leaves l) (hr : a ∈ leaves r) :
    event loc l r = 1 := by
  exact BoundedDup.shared_label_forces_duplication loc l r a hl hr

theorem composition_cost {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α)) (h : OverlapPlan b)
    (loc : α → Path) : cost loc (flatten b) = forestCost loc b + innerCount b := by
  exact BoundedDup.composition_cost b h loc

theorem common_label_cost {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α)) (a : α)
    (h : CommonLabel a b) (loc : α → Path) :
    cost loc (flatten b) = forestCost loc b + (leafCount b - 1) := by
  exact BoundedDup.common_label_cost b a h loc

theorem flatten_leafCount {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α)) :
    leafCount (flatten b) = leafSum leafCount b := by
  exact BoundedDup.flatten_leafCount b

theorem flatten_copies {α : Type*} [DecidableEq α] (b : BoundedDup.Tree (BoundedDup.Tree α)) (a : α) :
    copies a (flatten b) = leafSum (copies a) b := by
  exact BoundedDup.flatten_copies b a

theorem multiplicity_bound {α : Type*} [DecidableEq α] (b : BoundedDup.Tree (BoundedDup.Tree α))
    (h : All Unique b) (a : α) : copies a (flatten b) ≤ leafCount b := by
  exact BoundedDup.multiplicity_bound b h a

theorem five_tree_transfer {α : Type*} [DecidableEq α] (b : BoundedDup.Tree (BoundedDup.Tree α))
    (a : α) (ha : CommonLabel a b) (hu : All Unique b) (hf : leafCount b = 5)
    (loc : α → Path) :
    cost loc (flatten b) = forestCost loc b + 4 ∧
      ∀ x, copies x (flatten b) ≤ 5 := by
  exact BoundedDup.five_tree_transfer b a ha hu hf loc

theorem threshold_equivalence {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α)) (h : OverlapPlan b)
    (D : Set (α → Path)) (k : ℕ) :
    (∃ loc ∈ D, cost loc (flatten b) ≤ k + innerCount b) ↔
      ∃ loc ∈ D, forestCost loc b ≤ k := by
  exact BoundedDup.threshold_equivalence b h D k

theorem minimizers_equivalence {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α)) (h : OverlapPlan b)
    (D : Set (α → Path)) (loc : α → Path) :
    Minimizes D (fun s => cost s (flatten b)) loc ↔
      Minimizes D (fun s => forestCost s b) loc := by
  exact BoundedDup.minimizers_equivalence b h D loc

theorem minimum_value_equivalence {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α))
    (h : OverlapPlan b) (D : Set (α → Path)) (k : ℕ) :
    MinimumValue D (fun s => cost s (flatten b)) (k + innerCount b) ↔
      MinimumValue D (fun s => forestCost s b) k := by
  exact BoundedDup.minimum_value_equivalence b h D k

theorem excess_cost_preserved {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α)) (h : OverlapPlan b)
    (loc : α → Path) (k : ℕ) :
    cost loc (flatten b) - (k + innerCount b) = forestCost loc b - k := by
  exact BoundedDup.excess_cost_preserved b h loc k

theorem offset_optimum_bound (k c : ℕ) (hk : 0 < k) : k + c ≤ (c + 1) * k := by
  exact BoundedDup.offset_optimum_bound k c hk

theorem approximation_transfer {α : Type*} (b : BoundedDup.Tree (BoundedDup.Tree α)) (h : OverlapPlan b)
    (loc : α → Path) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : (cost loc (flatten b) : ℝ) ≤
      (1 + ε) * ((k : ℝ) + (innerCount b : ℝ))) :
    (forestCost loc b : ℝ) ≤ (1 + (leafCount b : ℝ) * ε) * (k : ℝ) := by
  exact BoundedDup.approximation_transfer b h loc k hk ε hε ha

theorem five_tree_decision {α : Type*} [DecidableEq α] (b : BoundedDup.Tree (BoundedDup.Tree α))
    (a : α) (ha : CommonLabel a b) (hu : All Unique b) (hf : leafCount b = 5)
    (D : Set (α → Path)) (k : ℕ) :
    ((∃ loc ∈ D, cost loc (flatten b) ≤ k + 4) ↔
      ∃ loc ∈ D, forestCost loc b ≤ k) ∧
      (∀ x, copies x (flatten b) ≤ 5) := by
  exact BoundedDup.five_tree_decision b a ha hu hf D k

theorem ownLoc_is_leafPath {α : Type*} [DecidableEq α] (t : BoundedDup.Tree α) (h : Unique t)
    (a : α) (ha : a ∈ leaves t) : (a, ownLoc t a) ∈ leafPaths t := by
  exact BoundedDup.ownLoc_is_leafPath t h a ha

theorem unique_self_cost_zero {α : Type*} [DecidableEq α] (t : BoundedDup.Tree α)
    (h : Unique t) : cost (ownLoc t) t = 0 := by
  exact BoundedDup.unique_self_cost_zero t h

theorem unique_minimum_zero {α : Type*} [DecidableEq α] (t : BoundedDup.Tree α) (h : Unique t) :
    MinimumValue (SpeciesCodes (leaves t).toFinset) (fun loc => cost loc t) 0 := by
  exact BoundedDup.unique_minimum_zero t h

theorem expansion_injective (e : Path) : Function.Injective (expand e) := by
  exact BoundedDup.expansion_injective e

theorem expansion_lcp (e p q : Path) :
    expand e (lcp p q) = lcp (expand e p) (expand e q) := by
  exact BoundedDup.expansion_lcp e p q

theorem cost_expansion {α : Type*} (e : Path) (loc : α → Path) (g : BoundedDup.Tree α) :
    cost (fun a => expand e (loc a)) g = cost loc g := by
  exact BoundedDup.cost_expansion e loc g

theorem cost_expansions {α : Type*} (es : List Path) (loc : α → Path) (g : BoundedDup.Tree α) :
    cost (fun a => expandMany es (loc a)) g = cost loc g := by
  exact BoundedDup.cost_expansions es loc g

theorem unique_apparent_zero {α : Type*} [DecidableEq α] (t : BoundedDup.Tree α)
    (h : Unique t) : apparentCount t = 0 := by
  exact BoundedDup.unique_apparent_zero t h

theorem composition_apparent {α : Type*} [DecidableEq α] (b : BoundedDup.Tree (BoundedDup.Tree α))
    (h : OverlapPlan b) :
    apparentCount (flatten b) = leafSum apparentCount b + innerCount b := by
  exact BoundedDup.composition_apparent b h

theorem five_tree_apparent {α : Type*} [DecidableEq α] (b : BoundedDup.Tree (BoundedDup.Tree α))
    (a : α) (ha : CommonLabel a b) (hu : All Unique b) (hf : leafCount b = 5) :
    apparentCount (flatten b) = 4 := by
  exact BoundedDup.five_tree_apparent b a ha hu hf

end BoundedDupChallenge
