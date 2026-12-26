module

public import CherryBoundary.Anchor

@[expose] public section

namespace CherryBoundary

open Finset BTree
open scoped BigOperators Classical

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def colorWord {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) :
    List α := by
  classical
  exact ((Finset.univ.filter (fun u => c.assign u = i)).toList).mergeSort
    (fun u v => decide (c.height u ≤ c.height v))

theorem colorWord_mem {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) (u : α) :
    u ∈ colorWord c i ↔ c.assign u = i := by
  classical
  have hp := List.mergeSort_perm ((Finset.univ.filter (fun u => c.assign u = i)).toList)
    (fun u v => decide (c.height u ≤ c.height v))
  unfold colorWord
  rw [hp.mem_iff]
  simp

theorem colorWord_nodup {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) :
    (colorWord c i).Nodup := by
  classical
  have hp := List.mergeSort_perm ((Finset.univ.filter (fun u => c.assign u = i)).toList)
    (fun u v => decide (c.height u ≤ c.height v))
  exact hp.nodup_iff.mpr (Finset.nodup_toList _)

theorem colorWord_ordered {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) :
    (colorWord c i).Pairwise (fun u v => c.height u ≤ c.height v) := by
  classical
  let r : α → α → Prop := fun u v => c.height u ≤ c.height v
  letI : IsTrans α r := ⟨fun _ _ _ h₁ h₂ => Nat.le_trans h₁ h₂⟩
  letI : Std.Total r := ⟨fun u v => Nat.le_total (c.height u) (c.height v)⟩
  simpa [colorWord, r] using
    List.pairwise_mergeSort' r ((Finset.univ.filter (fun u => c.assign u = i)).toList)

theorem colorWord_count {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) (u : α) :
    (colorWord c i).count u = if c.assign u = i then 1 else 0 := by
  classical
  by_cases h : c.assign u = i
  · simpa [h] using List.count_eq_one_of_mem (colorWord_nodup c i)
      ((colorWord_mem c i u).mpr h)
  · simp only [h, ↓reduceIte]
    exact List.count_eq_zero.mpr (by simpa [colorWord_mem] using h)

noncomputable def arm {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) :
    BTree (Option α) := BTree.chain ((colorWord c i).map some) (.leaf none)

theorem option_chain_none (s : List α) :
    (BTree.chain (s.map some) (.leaf (none : Option α))).mult none = 1 := by
  induction s with
  | nil => simp [BTree.chain,BTree.mult]
  | cons v s ih => simp [BTree.chain,BTree.mult,ih]

theorem option_chain_some (s : List α) (u : α) :
    (BTree.chain (s.map some) (.leaf (none : Option α))).mult (some u) = s.count u := by
  induction s with
  | nil => simp [BTree.chain,BTree.mult]
  | cons v s ih =>
    by_cases he : v=u
    · subst v
      simp [BTree.chain,BTree.mult,ih,List.count_cons,Nat.add_comm]
    · simp [BTree.chain,BTree.mult,ih,List.count_cons,he,Ne.symm he]

theorem arm_none {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) :
    (arm c i).mult none = 1 :=
  option_chain_none (colorWord c i)

theorem arm_some {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) (u : α) :
    (arm c i).mult (some u) = if c.assign u = i then 1 else 0 := by
  rw [arm,option_chain_some,colorWord_count]

theorem arm_cherries {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color) :
    (arm c i).cherries ≤ 1 := by
  simpa [arm, BTree.cherries] using
    BTree.chain_cherries ((colorWord c i).map some) (BTree.leaf (none : Option α))

theorem chain_some_pos (s : List α) {u : α} (hu : u ∈ s) :
    0 < (BTree.chain (s.map some) (.leaf (none : Option α))).mult (some u) := by
  rw [option_chain_some]
  exact List.count_pos_iff.mpr hu

theorem chain_none_pos (s : List α) :
    0 < (BTree.chain (s.map some) (.leaf (none : Option α))).mult none := by
  rw [option_chain_none]
  decide

/-- In a chain, smaller rank is shallower. This is an actual LCA-display theorem. -/
theorem ordered_chain_display (height : α → ℕ) (s : List α)
    (ho : s.Pairwise (fun u v => height u ≤ height v))
    {u v : α} (hu : u ∈ s) (hv : v ∈ s) (hlt : height v < height u) :
    (BTree.chain (s.map some) (.leaf (none : Option α))).Displays none (some u) (some v) := by
  induction s generalizing u v with
  | nil => simp at hu
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp hv with hv | hv
    · subst v
      have hu' : u ∈ s := by
        rcases List.mem_cons.mp hu with h | h
        · subst u; omega
        · exact h
      exact BTree.displays_cross_right _ _ (chain_none_pos s) (chain_some_pos s hu')
        (by simp [BTree.mult])
    · have hu' : u ∈ s := by
        rcases List.mem_cons.mp hu with h | h
        · subst u
          have hle := ha v hv
          omega
        · exact h
      exact BTree.displays_right _ _ (ih hs hu' hv hlt)

theorem arm_display {E : α → α → Prop} (c : OrderedColoring E) (i : c.Color)
    {u v : α} (he : E u v) (hu : c.assign u = i) (hv : c.assign v = i) :
    (arm c i).Displays none (some u) (some v) := by
  exact ordered_chain_display c.height (colorWord c i) (colorWord_ordered c i)
    ((colorWord_mem c i u).mpr hu) ((colorWord_mem c i v).mpr hv)
    (c.decreases u v he (hu.trans hv.symm))

/-- Join nonempty color arms by a binary caterpillar backbone. The empty-list default is used
only in elementary recursion lemmas; a coloring's actual palette is nonempty. -/
noncomputable def forest {E : α → α → Prop} (c : OrderedColoring E) : List c.Color →
    BTree (Option α)
  | [] => .leaf none
  | [i] => arm c i
  | i :: j :: s => .fork (arm c i) (forest c (j :: s))

theorem forest_some {E : α → α → Prop} (c : OrderedColoring E) (s : List c.Color) (u : α) :
    (forest c s).mult (some u) = s.count (c.assign u) := by
  classical
  induction s with
  | nil => simp [forest, BTree.mult]
  | cons i s ih =>
    cases s with
    | nil =>
      simp only [forest,arm_some,List.count_cons,List.count_nil]
      by_cases he : c.assign u=i
      · simp [he]
      · simp [he,Ne.symm he]
    | cons j s =>
      simp only [forest, BTree.mult, arm_some, ih, List.count_cons]
      by_cases he : c.assign u=i
      · simp [he,Nat.add_comm]
      · simp [he,Ne.symm he]

theorem forest_none {E : α → α → Prop} (c : OrderedColoring E) (s : List c.Color) :
    (forest c s).mult none = max 1 s.length := by
  induction s with
  | nil => simp [forest, BTree.mult]
  | cons i s ih =>
    cases s with
    | nil => simp [forest, arm_none]
    | cons j s =>
      simp only [forest, BTree.mult, arm_none] at *
      simp only [List.length_cons] at *
      omega

theorem forest_cherries {E : α → α → Prop} (c : OrderedColoring E) (s : List c.Color) :
    (forest c s).cherries ≤ max 1 s.length := by
  induction s with
  | nil => simp [forest, BTree.cherries]
  | cons i s ih =>
    cases s with
    | nil => simpa [forest] using arm_cherries c i
    | cons j s =>
      have hjoin := BTree.cherries_fork_le (arm c i) (forest c (j :: s))
      have harm := arm_cherries c i
      change (BTree.fork (arm c i) (forest c (j :: s))).cherries ≤ _
      simp only [List.length_cons] at *
      omega

theorem forest_none_pos {E : α → α → Prop} (c : OrderedColoring E) (s : List c.Color) :
    0 < (forest c s).mult none := by rw [forest_none]; omega

theorem forest_some_pos {E : α → α → Prop} (c : OrderedColoring E) (s : List c.Color)
    {u : α} (hu : c.assign u ∈ s) : 0 < (forest c s).mult (some u) := by
  classical
  rw [forest_some]
  exact List.count_pos_iff.mpr hu

theorem forest_display {E : α → α → Prop} (c : OrderedColoring E) (s : List c.Color)
    {u v : α} (he : E u v) (hu : c.assign u ∈ s) (hv : c.assign v ∈ s) :
    (forest c s).Displays none (some u) (some v) := by
  classical
  induction s generalizing u v with
  | nil => simp at hu
  | cons i s ih =>
    cases s with
    | nil =>
      have hu' : c.assign u = i := by simpa using hu
      have hv' : c.assign v = i := by simpa using hv
      exact arm_display c i he hu' hv'
    | cons j s =>
      by_cases hui : c.assign u = i
      · by_cases hvi : c.assign v = i
        · exact BTree.displays_left _ _ (arm_display c i he hui hvi)
        · have hv' : c.assign v ∈ j :: s := by simpa [hvi] using hv
          exact BTree.displays_cross_left _ _ (by simp [arm_none])
            (by simp [arm_some, hui]) (forest_some_pos c (j :: s) hv')
      · have hu' : c.assign u ∈ j :: s := by simpa [hui] using hu
        by_cases hvi : c.assign v = i
        · exact BTree.displays_cross_right _ _ (forest_none_pos c (j :: s))
            (forest_some_pos c (j :: s) hu') (by simp [arm_some, hvi])
        · have hv' : c.assign v ∈ j :: s := by simpa [hvi] using hv
          exact BTree.displays_right _ _ (ih he hu' hv')

noncomputable def coloringTree {E : α → α → Prop} (c : OrderedColoring E) :
    BTree (Option α) := forest c (Finset.univ.toList)

theorem coloringTree_some {E : α → α → Prop} (c : OrderedColoring E) (u : α) :
    (coloringTree c).mult (some u) = 1 := by
  classical
  rw [coloringTree, forest_some]
  exact List.count_eq_one_of_mem (Finset.nodup_toList _) (by simp)

theorem coloringTree_none {E : α → α → Prop} (c : OrderedColoring E) :
    (coloringTree c).mult none = Fintype.card c.Color := by
  classical
  rw [coloringTree, forest_none]
  have hpos := Fintype.card_pos (α := c.Color)
  simp only [Finset.length_toList, Finset.card_univ]
  omega

theorem coloringTree_covers {E : α → α → Prop} (c : OrderedColoring E) :
    (coloringTree c).Covers := by
  intro a
  cases a with
  | none => rw [coloringTree_none]; exact Fintype.card_pos
  | some u => rw [coloringTree_some]; decide

theorem coloringTree_consistent {E : α → α → Prop} (c : OrderedColoring E) :
    AnchorConsistent E (coloringTree c) := by
  classical
  intro u v he
  exact forest_display c Finset.univ.toList he (by simp) (by simp)

theorem coloringTree_duplications {E : α → α → Prop} (c : OrderedColoring E) :
    (coloringTree c).duplications = Fintype.card c.Color - 1 := by
  classical
  simp [BTree.duplications, Fintype.sum_option, coloringTree_none, coloringTree_some]

theorem coloringTree_cherries {E : α → α → Prop} (c : OrderedColoring E) :
    (coloringTree c).cherries ≤ Fintype.card c.Color := by
  classical
  have h := forest_cherries c Finset.univ.toList
  have hpos := Fintype.card_pos (α := c.Color)
  simpa only [coloringTree, Finset.length_toList, Finset.card_univ,
    max_eq_right (Nat.succ_le_iff.mpr hpos)] using h

/-- Reconstruction uses one anchor occurrence per color and one occurrence of every other taxon. -/
theorem common_anchor_upper {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop} (c : OrderedColoring E) :
    ∃ t : BTree (Option α), t.Covers ∧ AnchorConsistent E t ∧
      (∀ u : α, t.mult (some u) = 1) ∧
      t.duplications = Fintype.card c.Color - 1 ∧ t.cherries ≤ Fintype.card c.Color :=
  ⟨coloringTree c, coloringTree_covers c, coloringTree_consistent c,
    coloringTree_some c, coloringTree_duplications c, coloringTree_cherries c⟩

end CherryBoundary
