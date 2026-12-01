module

public import MaximumWidth.Main

@[expose] public section

namespace MaximumWidthChallenge

open MaximumWidth

theorem level_feasible (n k j : ℕ) (positive : 0<j) :
    (∃ t : Binary, leaves t=n ∧ width t (k+1)=2*j) ↔ j≤2^k ∧ levelCost k j≤n := by
  exact MaximumWidth.level_feasible n k j positive

theorem width_feasible (n j : ℕ) (positive : 0<j) :
    (∃ t : Binary, ∃ k : ℕ, leaves t=n ∧ width t (k+1)=2*j) ↔ widthCost j≤n := by
  exact MaximumWidth.width_feasible n j positive

theorem feasible_depths (n j k : ℕ) (positive : 0<j) :
    (∃ t : Binary, leaves t=n ∧ width t (k+1)=2*j) ↔
    Nat.clog 2 j ≤ k ∧ widthCost j + (k - Nat.clog 2 j) ≤ n := by
  exact MaximumWidth.feasible_depths n j k positive

theorem binary_maximum (n : ℕ) (positive : 0<n) :
    (∃ t : Binary, leaves t=n ∧ peak t=maximum n) ∧
      ∀ t : Binary, leaves t=n → peak t≤maximum n := by
  exact MaximumWidth.binary_maximum n positive

theorem widthCost_strict : StrictMono widthCost := by
  exact MaximumWidth.widthCost_strict

theorem maximizing_graft (t : Binary) (n : ℕ) (size : 2≤n) :
    (leaves t=n ∧ peak t=maximum n) ↔
      ∃ (h : ℕ) (pruned : Binary) (grafts : List Binary), 0<h ∧
        Grafted h pruned grafts t ∧ width pruned h=maximum n ∧
        shallow h pruned+(grafts.map leaves).sum=n := by
  exact MaximumWidth.maximizing_graft t n size

theorem maximizing_graft_at (t : Binary) (n h : ℕ) :
    (leaves t=n ∧ width t h=maximum n) ↔
      ∃ (pruned : Binary) (grafts : List Binary), Grafted h pruned grafts t ∧
        width pruned h=maximum n ∧ shallow h pruned+(grafts.map leaves).sum=n := by
  exact MaximumWidth.maximizing_graft_at t n h

theorem maximum_depths (n j k : ℕ) (hj : 0<j) (target : maximum n=2*j) (size : 2≤n) :
    (∃ t : Binary, leaves t=n ∧ peak t=maximum n ∧ width t (k+1)=2*j) ↔
      Nat.clog 2 j≤k ∧ widthCost j+(k-Nat.clog 2 j)≤n := by
  exact MaximumWidth.maximum_depths n j k hj target size

theorem arbitrary_maximum (n : ℕ) (positive : 0<n) :
    (∃ (h : ℕ) (t : Rooted h), leafCount h t=n ∧ generalPeak h t=n) ∧
      ∀ (h : ℕ) (t : Rooted h), leafCount h t=n → generalPeak h t≤n := by
  exact MaximumWidth.arbitrary_maximum n positive

theorem general_peak (h : ℕ) (t : Rooted h) :
    generalPeak h t≤leafCount h t ∧
      (generalPeak h t=leafCount h t ↔ ∃ d≤h, EqualDepth h t d) := by
  exact MaximumWidth.general_peak h t

theorem layer_spec (h n : ℕ) (t : Rooted h) :
    t ∈ layer h n ↔ EqualDepth h t h ∧ leafCount h t≤n := by
  exact MaximumWidth.layer_spec h n t

theorem maximizing_shapes_spec (n h : ℕ) (t : Rooted h) :
    (⟨h,t⟩ : Σ h : ℕ, Rooted h) ∈ maximizingShapes n ↔
      EqualDepth h t h ∧ leafCount h t=n := by
  exact MaximumWidth.maximizing_shapes_spec n h t

theorem maximizing_shapes_count (n : ℕ) :
    (maximizingShapes n).card =
      ∑ h ∈ Finset.range (Nat.log 2 n+1), (layerExact h n).card := by
  exact MaximumWidth.maximizing_shapes_count n

theorem width_recursion :
    (∀ (h : ℕ) (t : Rooted h), (state h t).1=generalPeak h t) ∧
    state 0 ()=(1,encodeProfile [1]) ∧
    (∀ h : ℕ, state (h+1) (.inl ())=(1,encodeProfile [1])) ∧
    ∀ (h : ℕ) (c : {ms : Multiset (Rooted h) // 2≤ms.card}),
      state (h+1) (.inr c)=joinStates (c.val.map (state h)) := by
  exact MaximumWidth.width_recursion

theorem no_scalar_recursion :
    ¬ ∃ f : (ℕ×ℕ) → (ℕ×ℕ) → ℕ, ∀ a b : Binary,
        peak (.fork a b)=f (leaves a,peak a) (leaves b,peak b) := by
  exact MaximumWidth.no_scalar_recursion

theorem example_maxima : maximum 12=10 ∧ maximum 13=12 := by
  exact MaximumWidth.example_maxima

end MaximumWidthChallenge
