module

public import QuintetAmalgamation.Tree

@[expose] public section

open scoped NNReal

/-!
The canonical quintet is `(01, 2, 34)`. Its display predicate uses the two
unrooted internal splits of the explicitly pruned tree. The local predicate
instead tests the three components at an internal vertex. Their equality is
proved by a structural pruning lemma and a finite five-leaf certificate.
-/
namespace QuintetAmalgamation

variable {α ι : Type*}

theorem centerPattern_comm (B C D : Finset Five) :
    centerPattern B C D ↔ centerPattern C B D := by
  unfold centerPattern
  tauto

theorem centerHit_comm (B C D : Finset Five) : centerHit B C D = centerHit C B D := by
  unfold centerHit
  by_cases h : centerPattern B C D
  · rw [ite_eq_left h, ite_eq_left ((centerPattern_comm B C D).mp h)]
  · have h' := fun hp => h ((centerPattern_comm B C D).mpr hp)
    rw [ite_eq_right h, ite_eq_right h']

private theorem empty_ne_leftPair : (∅ : Finset Five) ≠ leftPair := by decide
private theorem empty_ne_middle : (∅ : Finset Five) ≠ middle := by decide
private theorem empty_ne_rightPair : (∅ : Finset Five) ≠ rightPair := by decide

@[simp] theorem centerHit_empty_left (C D : Finset Five) : centerHit ∅ C D = 0 := by
  simp [centerHit, centerPattern, empty_ne_leftPair, empty_ne_middle, empty_ne_rightPair]

@[simp] theorem centerHit_empty_right (B D : Finset Five) : centerHit B ∅ D = 0 := by
  simp [centerHit, centerPattern, empty_ne_leftPair, empty_ne_middle, empty_ne_rightPair]

@[simp] theorem centerHit_empty_outside (B C : Finset Five) : centerHit B C ∅ = 0 := by
  simp [centerHit, centerPattern, empty_ne_leftPair, empty_ne_middle, empty_ne_rightPair]

def centers : Tree Five → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .fork l r => centers l + centers r +
      centerHit l.leaves r.leaves (Finset.univ \ (l.leaves ∪ r.leaves))

theorem centers_join (l r : Tree Five) :
    centers (Tree.join l r) = centers l + centers r +
      centerHit l.leaves r.leaves (Finset.univ \ (l.leaves ∪ r.leaves)) := by
  cases l <;> cases r <;> simp [Tree.join, centers, Tree.leaves]

section FiniteCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

/-- The root split partitions the five-leaf certification. Each test filters
out the representatives satisfying the identity and checks that none remain. -/
private theorem finite_five_root (B : Finset Five)
    (hB : B ∈ splits (Finset.univ : Finset Five)) :
    ((allTrees 4 B).bind fun l =>
      (allTrees 4 (Finset.univ \ B)).map (Tree.fork l)).filter
        (fun t => centers t ≠ if Displays t then 1 else 0) = 0 := by
  fin_cases hB <;> decide +kernel

theorem finite_five_identity :
    ∀ t ∈ allTrees 5 (Finset.univ : Finset Five),
      centers t = if Displays t then 1 else 0 := by
  intro t ht
  have hcard : (Finset.univ : Finset Five).card ≠ 1 := by decide
  rw [allTrees, ite_eq_right hcard] at ht
  obtain ⟨B, hB, ht⟩ := Multiset.mem_bind.mp ht
  exact not_not.mp (Multiset.filter_eq_nil.mp (finite_five_root B hB) t ht)

end FiniteCertificate

@[simp] theorem selectedLeaves_empty (pick : α → Option Five) :
    selectedLeaves pick Tree.empty = ∅ := rfl

@[simp] theorem selectedLeaves_fork (pick : α → Option Five) (l r : Tree α) :
    selectedLeaves pick (.fork l r) = selectedLeaves pick l ∪ selectedLeaves pick r := by
  simp [selectedLeaves, Tree.labels]

@[simp] theorem leaves_prune (pick : α → Option Five) (t : Tree α) :
    (Tree.prune pick t).leaves = selectedLeaves pick t := by
  rw [Tree.leaves_eq_toFinset, Tree.labels_prune]
  rfl

/-- Deletion and unary suppression preserve the local sum: suppressed vertices
have an empty selected component and hence contribute zero. -/
theorem pruning_preserves_centers (pick : α → Option Five) (t : Tree α) :
    selectedCenters pick t = centers (Tree.prune pick t) := by
  induction t with
  | empty => rfl
  | leaf a => cases h : pick a <;> simp [selectedCenters, Tree.prune, h, centers]
  | fork l r ihl ihr =>
      simp [selectedCenters, Tree.prune, centers_join, ihl, ihr]

section

-- Reuse the checked enumeration theorem without unfolding the representatives.
attribute [local irreducible] allTrees

/-- The unrestricted local identity. Exactly five distinct selected leaves are
required; the full tree may have arbitrarily many other leaves and any root. -/
theorem quintet_locality (pick : α → Option Five) (t : QuintetAmalgamation.Tree α)
    (hnodup : (t.labels.filterMap pick).Nodup)
    (hfull : selectedLeaves pick t = Finset.univ) :
    selectedCenters pick t = if Displays (Tree.prune pick t) then 1 else 0 := by
  rw [pruning_preserves_centers]
  let u := Tree.prune pick t
  change centers u = if Displays u then 1 else 0
  have hg : u.Good := Tree.good_prune pick t hnodup
  have hu : u.leaves = Finset.univ := by simpa [u] using hfull
  have hn : u ≠ Tree.empty := by
    intro he
    have hc := congrArg Finset.card hu
    simp [he, Tree.leaves] at hc
  have hs : u.size = 5 := by
    rw [← Tree.good_card hg, hu]
    simp
  have hm : u ∈ allTrees 5 (Finset.univ : Finset Five) := by
    rw [← hu]
    exact allTrees_complete 5 u hg hn hs.le
  exact finite_five_identity u hm

end

section Weighted

variable [DecidableEq α] [Fintype ι]

/-- Restrict a taxon set to a quintet's five labels. -/

@[simp] theorem selectSet_empty (pick : α → Option Five) : selectSet pick ∅ = ∅ := by
  simp [selectSet]

@[simp] theorem selectSet_union (pick : α → Option Five) (B C : Finset α) :
    selectSet pick (B ∪ C) = selectSet pick B ∪ selectSet pick C := by
  simp [selectSet, Finset.union_biUnion]

theorem selectedLeaves_eq_selectSet (pick : α → Option Five) (t : Tree α) :
    selectedLeaves pick t = selectSet pick t.leaves := by
  induction t with
  | empty => simp [Tree.leaves]
  | leaf a => cases h : pick a <;> simp [selectedLeaves, Tree.labels, Tree.leaves, selectSet, h]
  | fork l r ihl ihr => simp [Tree.leaves, ihl, ihr]

/-- The third selected component is the complement of the two child components
within the input quintet. For a valid ambient tree this is `X \ (B ∪ C)`. -/

theorem quintetWeight_comm (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (B C : Finset α) : quintetWeight pick w B C = quintetWeight pick w C B := by
  unfold quintetWeight
  apply Finset.sum_congr rfl
  intro i hi
  rw [centerHit_comm, Finset.union_comm (selectSet (pick i) B) (selectSet (pick i) C)]

theorem score_eq_weighted_centers (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (t : Tree α) :
    t.score (quintetWeight pick w) = ∑ i, w i * (selectedCenters (pick i) t : ℝ≥0) := by
  induction t with
  | empty => simp [Tree.score, selectedCenters]
  | leaf a => simp [Tree.score, selectedCenters]
  | fork l r ihl ihr =>
      simp only [Tree.score, ihl, ihr, selectedCenters, Nat.cast_add, mul_add,
        Finset.sum_add_distrib, quintetWeight, selectedLeaves_eq_selectSet]

/-- Weighted intact-quintet agreement is an additive local tree score. -/
theorem weighted_quintet_locality (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (t : QuintetAmalgamation.Tree α) (hnodup : ∀ i, (t.labels.filterMap (pick i)).Nodup)
    (hfull : ∀ i, selectedLeaves (pick i) t = Finset.univ) :
    t.score (quintetWeight pick w) = displayScore pick w t := by
  rw [score_eq_weighted_centers]
  unfold displayScore
  apply Finset.sum_congr rfl
  intro i hi
  rw [quintet_locality (pick i) t (hnodup i) (hfull i)]
  split_ifs <;> simp

theorem quintetWeight_zero_full (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (B C : Finset α) (h : ∀ i, selectSet (pick i) (B ∪ C) = Finset.univ) :
    quintetWeight pick w B C = 0 := by
  unfold quintetWeight
  apply Finset.sum_eq_zero
  intro i hi
  have hh := h i
  rw [selectSet_union] at hh
  simp [hh]

/-- Attach the anchor tip through an artificial degree-two root. It contributes
zero, so optimizing the other leaves gives the unrooted objective exactly. -/
theorem anchored_score (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (anchor : α) (t : Tree α)
    (hnodup : ∀ i, ((Tree.fork (.leaf anchor) t).labels.filterMap (pick i)).Nodup)
    (hfull : ∀ i, selectedLeaves (pick i) (Tree.fork (.leaf anchor) t) = Finset.univ) :
    t.score (quintetWeight pick w) = displayScore pick w (Tree.fork (.leaf anchor) t) := by
  have hw : quintetWeight pick w {anchor} t.leaves = 0 := by
    apply quintetWeight_zero_full
    intro i
    simpa [selectedLeaves_eq_selectSet, Tree.leaves] using hfull i
  have he := weighted_quintet_locality pick w (Tree.fork (.leaf anchor) t) hnodup hfull
  simpa [Tree.score, Tree.leaves, hw] using he

/-- A selector names each selected taxon once. This is the usual validity
condition for five distinct labels in an input quintet. -/

theorem selected_nodup (pick : α → Option Five) (hp : SelectorInjective pick)
    (t : Tree α) (ht : t.Good) : (t.labels.filterMap pick).Nodup := by
  exact List.Nodup.filterMap
    (fun a a' b ha hb => hp a a' b (Option.mem_def.mp ha) (Option.mem_def.mp hb)) ht.2

/-- Anchored semantics from ordinary tree and input validity hypotheses. -/
theorem anchored_score_of_valid (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (anchor : α) (A : Finset α) (t : QuintetAmalgamation.Tree α)
    (ht : t.Good) (hn : t ≠ Tree.empty) (hA : t.leaves = A) (ha : anchor ∉ A)
    (hinj : ∀ i, SelectorInjective (pick i))
    (hfull : ∀ i, selectSet (pick i) ({anchor} ∪ A) = Finset.univ) :
    t.score (quintetWeight pick w) = displayScore pick w (Tree.fork (.leaf anchor) t) := by
  have hg : (Tree.fork (.leaf anchor) t).Good := by
    apply (Tree.good_fork_iff (.leaf anchor) t).mpr
    refine ⟨Tree.good_leaf anchor, ht, by simp, hn, ?_⟩
    apply Finset.disjoint_left.mpr
    intro a hab hat
    have he : a = anchor := Finset.mem_singleton.mp hab
    subst a
    exact ha (hA ▸ hat)
  apply anchored_score
  · intro i
    exact selected_nodup (pick i) (hinj i) _ hg
  · intro i
    simpa [selectedLeaves_eq_selectSet, Tree.leaves, hA] using hfull i

end Weighted
end QuintetAmalgamation
