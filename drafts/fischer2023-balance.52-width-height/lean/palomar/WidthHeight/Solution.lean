module

public import WidthHeight.Main

@[expose] public section
namespace WidthHeightChallenge
open MaximumWidth WidthHeight

/-- Theorem 2, supporting height bound. -/
theorem height_add_one_le_leaves (t : Binary) : height t+1 ≤ leaves t := by
  exact WidthHeight.height_add_one_le_leaves t

/-- Theorem 4, supporting capacity bound. -/
theorem leaves_le_height_capacity (t : Binary) : leaves t ≤ 2^(height t) := by
  exact WidthHeight.leaves_le_height_capacity t

/-- Lemma 1, upper capacity. -/
theorem leaf_capacity (t : Binary) (h k : ℕ) (ht : height t≤h) (kh : k<h) :
    leaves t ≤ capacity h k (live t k) := by
  exact WidthHeight.leaf_capacity t h k ht kh

/-- Lemma 1, allowed split. -/
theorem grow_preserving_frontier (t : Binary) (h k : ℕ)
    (ht : height t≤h) (kh : k<h)
    (room : leaves t < capacity h k (live t k)) :
    ∃ u : Binary, leaves u=leaves t+1 ∧ height t≤height u ∧
      height u≤h ∧ live u k=live t k := by
  exact WidthHeight.grow_preserving_frontier t h k ht kh room

/-- Lemma 1, every intermediate budget. -/
theorem fill_preserving_frontier (t : Binary) (h k extra : ℕ)
    (ht : height t≤h) (kh : k<h) :
    leaves t+extra ≤ capacity h k (live t k) →
    ∃ u : Binary, leaves u=leaves t+extra ∧ height t≤height u ∧
      height u≤h ∧ live u k=live t k := by
  exact WidthHeight.fill_preserving_frontier t h k extra ht kh

/-- Theorem 2, necessary depth loss. -/
theorem trim_depth_loss (t : Binary) (d : ℕ) :
    height t+leaves (trim d t) ≤ leaves t+d := by
  exact WidthHeight.trim_depth_loss t d

/-- Theorem 2, minimum seed. -/
theorem minimum_frontier_at_height (k j : ℕ) (pos : 0<j) (fits : j≤2^k) :
    ∃ t : Binary, live t k=j ∧ leaves t=levelCost k j ∧ height t=k+1 := by
  exact WidthHeight.minimum_frontier_at_height k j pos fits

/-- Theorem 2, stretching the seed. -/
theorem stretch_spec (t : Binary) (e : ℕ) :
    leaves (stretch t e)=leaves t+e ∧ height (stretch t e)=height t+e ∧
      ∀ k<height t, live (stretch t e) k=live t k := by
  exact WidthHeight.stretch_spec t e

/-- Theorem 2, exact feasibility. -/
theorem exact_height_frontier (n h k j : ℕ) (pos : 0<j) (kh : k<h) :
    (∃ t : Binary, leaves t=n ∧ height t=h ∧ width t (k+1)=2*j) ↔
      j≤2^k ∧ levelCost k j+(h-k-1)≤n ∧ n≤capacity h k j := by
  exact WidthHeight.exact_height_frontier n h k j pos kh

/-- Lemma 3, feasibility. -/
theorem top_feasible (k n : ℕ) (lo : 2^k<n) :
    0<top k n ∧ top k n≤2^k ∧ levelCost k (top k n)≤n := by
  exact WidthHeight.top_feasible k n lo

/-- Lemma 3, maximality. -/
theorem feasible_le_top (k n j : ℕ) (pos : 0<j) (fits : j≤2^k)
    (budget : levelCost k j≤n) : j≤top k n := by
  exact WidthHeight.feasible_le_top k n j pos fits budget

/-- Lemma 3, large frontier. -/
theorem top_large (k n : ℕ) (lo : 2^k<n) : 2^k≤2*top k n := by
  exact WidthHeight.top_large k n lo

/-- Lemma 3, height capacity. -/
theorem top_has_capacity (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1)) :
    n≤capacity (k+1) k (top k n) := by
  exact WidthHeight.top_has_capacity k n lo hi

/-- Theorem 4, simultaneous attainment. -/
theorem simultaneous_extrema (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1)) :
    (∃ t : Binary, leaves t=n ∧ height t=k+1 ∧
      width t (k+1)=2*top k n ∧ peak t=2*top k n) ∧
    ∀ t : Binary, leaves t=n → peak t≤2*top k n ∧ k+1≤height t := by
  exact WidthHeight.simultaneous_extrema k n lo hi

/-- Theorem 4, complete binary maximum. -/
theorem binary_ratio_maximum (n : ℕ) (many : 2≤n) :
    (∃ t : Binary, leaves t=n ∧ binaryRatio t=ratioMaximum n) ∧
    ∀ t : Binary, leaves t=n →
      binaryRatio t≤ratioMaximum n ∧
      (binaryRatio t=ratioMaximum n ↔
        height t=minimumHeight n ∧ peak t=2*top (minimumHeight n-1) n) := by
  exact WidthHeight.binary_ratio_maximum n many

/-- Theorem 4, every maximizer. -/
theorem ratio_eq_iff (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) :
    binaryRatio t = ((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) ↔
      height t=k+1 ∧ peak t=2*top k n := by
  exact WidthHeight.ratio_eq_iff k n lo hi t nt

/-- Theorem 4, last two levels. -/
theorem ratio_maximizers_last_levels (k n : ℕ) (lo : 2^k<n) (hi : n≤2^(k+1))
    (t : Binary) (nt : leaves t=n) :
    binaryRatio t = ((2*top k n : ℕ) : ℚ)/((k+1 : ℕ) : ℚ) ↔
      height t=k+1 ∧
        (width t (k+1)=2*top k n ∨ width t k=2*top k n) := by
  exact WidthHeight.ratio_maximizers_last_levels k n lo hi t nt

/-- Theorem 4, penultimate restriction. -/
theorem penultimate_peak (k n : ℕ) (lo : 2^k<n) (t : Binary)
    (atDepth : width t k=2*top k n) : 2*top k n=2^k := by
  exact WidthHeight.penultimate_peak k n lo t atDepth

/-- Theorem 5, arbitrary trees. -/
theorem arbitrary_ratio_maximum (n : ℕ) (many : 2≤n) :
    (∃ t : Rooted 1, leafCount 1 t=n ∧ generalRatio 1 t=(n : ℚ)) ∧
    ∀ (h : ℕ) (t : Rooted h), leafCount h t=n →
      generalRatio h t≤(n : ℚ) ∧
      (generalRatio h t=(n : ℚ) ↔ EqualDepth h t 1) := by
  exact WidthHeight.arbitrary_ratio_maximum n many

/-- Theorem 5, unique star shape. -/
theorem height_one_iff_star (h : ℕ) (t : Rooted h) (many : 2≤leafCount h t) :
    generalHeight h t=1 ↔ EqualDepth h t 1 := by
  exact WidthHeight.height_one_iff_star h t many

/-- Theorem 6, symmetric recursion. -/
theorem ratio_recursion (h : ℕ)
    (children : {ms : Multiset (Rooted h) // 2≤ms.card}) :
    ratioState (h+1) (.inr children)=joinRatioStates (children.val.map (ratioState h)) := by
  exact WidthHeight.ratio_recursion h children

/-- Theorem 6, leaf state. -/
theorem ratio_leaf_state (h : ℕ) :
    ratioState (h+1) (.inl ())=(0,encodeProfile [1]) := by
  exact WidthHeight.ratio_leaf_state h

/-- Theorem 6, zero ambient bound. -/
theorem ratio_zero_state : ratioState 0 ()=(0,encodeProfile [1]) := by
  exact WidthHeight.ratio_zero_state 

/-- Theorem 6, scalar obstruction. -/
theorem no_summary_recursion :
    ¬ ∃ f : (ℕ×ℕ×ℕ) → (ℕ×ℕ×ℕ) → ℚ, ∀ a b : Binary,
      binaryRatio (.fork a b)=f (leaves a,height a,peak a) (leaves b,height b,peak b) := by
  exact WidthHeight.no_summary_recursion 

/-- Section 1, unlabelled binary shapes. -/
theorem ratio_shape_invariant {a b : Binary} (same : SameShape a b) :
    binaryRatio a=binaryRatio b := by
  exact WidthHeight.ratio_shape_invariant same

/-- Theorem 6, actual height. -/
theorem profile_reports_height (h : ℕ) (t : Rooted h) :
    profileHeight (profile h t)=generalHeight h t := by
  exact WidthHeight.profile_reports_height h t

/-- Theorem 6, requested statistic. -/
theorem profile_reports_ratio (h : ℕ) (t : Rooted h) :
    profileRatio (profile h t)=generalRatio h t := by
  exact WidthHeight.profile_reports_ratio h t

end WidthHeightChallenge
