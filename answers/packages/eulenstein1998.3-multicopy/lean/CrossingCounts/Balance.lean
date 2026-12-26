import CrossingCounts.TreeCounts

namespace CrossingCounts.Tree

variable {α : Type*}

lemma all_marked_iff (p : α → Bool) (t : Tree α) :
    t.allMarked p = true ↔ ∀ a ∈ t.labels, p a = true := by
  induction t with
  | leaf a => simp [allMarked, labels]
  | fork l r ihl ihr =>
    simp only [allMarked, Bool.and_eq_true, ihl, ihr, labels, List.mem_append]
    constructor
    · rintro ⟨hl, hr⟩ a (ha | ha)
      · exact hl a ha
      · exact hr a ha
    · intro h
      exact ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩

lemma some_marked_iff (p : α → Bool) (t : Tree α) :
    t.someMarked p = true ↔ ∃ a ∈ t.labels, p a = true := by
  induction t with
  | leaf a => simp [someMarked, labels]
  | fork l r ihl ihr =>
    simp only [someMarked, Bool.or_eq_true, ihl, ihr, labels, List.mem_append]
    constructor
    · rintro (⟨a, ha, hp⟩ | ⟨a, ha, hp⟩)
      · exact ⟨a, Or.inl ha, hp⟩
      · exact ⟨a, Or.inr ha, hp⟩
    · rintro ⟨a, ha | ha, hp⟩
      · exact Or.inl ⟨a, ha, hp⟩
      · exact Or.inr ⟨a, ha, hp⟩

lemma node_sum_eq (f : Tree α → ℕ) (t : Tree α) :
    t.nodeSum f = t.internalSum f + t.leafSum (fun a => f (.leaf a)) := by
  induction t with
  | leaf a => simp [nodeSum, internalSum, leafSum]
  | fork l r ihl ihr =>
    simp only [nodeSum, internalSum, leafSum, ihl, ihr]
    omega

lemma leaf_sum_add (f h : α → ℕ) (t : Tree α) :
    t.leafSum (fun a => f a + h a) = t.leafSum f + t.leafSum h := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
    simp only [leafSum, ihl, ihr]
    omega

lemma leaf_sum_congr {f h : α → ℕ} (t : Tree α) (he : ∀ a, f a = h a) :
    t.leafSum f = t.leafSum h := by
  induction t with
  | leaf a => exact he a
  | fork l r ihl ihr => simp [leafSum, ihl, ihr]

lemma node_sum_add (f h : Tree α → ℕ) (t : Tree α) :
    t.nodeSum (fun a => f a + h a) = t.nodeSum f + t.nodeSum h := by
  induction t with
  | leaf a => rfl
  | fork l r ihl ihr =>
    simp only [nodeSum, ihl, ihr]
    omega

lemma node_sum_congr {f h : Tree α → ℕ} (t : Tree α) (he : ∀ c, f c = h c) :
    t.nodeSum f = t.nodeSum h := by
  induction t with
  | leaf a => exact he (.leaf a)
  | fork l r ihl ihr => simp [nodeSum, ihl, ihr, he]

lemma node_sum_zero_of {f : Tree α → ℕ} (t : Tree α) (hz : t.allClades (f · = 0)) :
    t.nodeSum f = 0 := by
  induction t with
  | leaf a => exact hz
  | fork l r ihl ihr =>
    obtain ⟨hroot, hl, hr⟩ := hz
    simp [nodeSum, hroot, ihl hl, ihr hr]

lemma all_clades_imp {p q : Tree α → Prop} (t : Tree α)
    (h : t.allClades p) (step : ∀ c, p c → q c) : t.allClades q := by
  induction t with
  | leaf a => exact step (.leaf a) h
  | fork l r ihl ihr =>
    obtain ⟨hroot, hl, hr⟩ := h
    exact ⟨step (.fork l r) hroot, ihl hl, ihr hr⟩

lemma leaf_tally [DecidableEq α] (s : Tree α) (a : α) :
    s.leafSum (fun b => tally (decide (a = b))) = s.labels.count a := by
  induction s with
  | leaf b =>
    by_cases h : a = b
    · subst b; simp [leafSum, labels, tally]
    · have hb : b ≠ a := Ne.symm h
      simp [leafSum, labels, tally, h, hb]
  | fork l r ihl ihr => simp [leafSum, labels, ihl, ihr, List.count_append]

lemma copies_eq_leaves [DecidableEq α] (s g : Tree α)
    (hn : s.labels.Nodup) (hc : g.allMarked s.contains = true) :
    s.leafSum (fun a => g.hits (fun b => decide (b = a))) = g.leaves := by
  induction g with
  | leaf a =>
    have ha : a ∈ s.labels := by simpa [allMarked, contains] using hc
    simp_rw [hits_leaf]
    rw [leaf_tally, List.count_eq_one_of_mem hn ha]
    rfl
  | fork l r ihl ihr =>
    have both : l.allMarked s.contains = true ∧ r.allMarked s.contains = true := by
      simpa [allMarked] using hc
    simp_rw [hits_fork]
    rw [leaf_sum_add, ihl both.1, ihr both.2]
    simp [leaves, labels]

lemma contains_leaf [DecidableEq α] (a b : α) :
    (leaf a).contains b = decide (b = a) := by simp [contains, labels]

lemma clade_present [DecidableEq α] (s g : Tree α) :
    g.someMarked s.contains = s.someMarked g.labelPresent := by
  apply Bool.eq_iff_iff.mpr
  rw [some_marked_iff, some_marked_iff]
  constructor
  · rintro ⟨a, ha, hs⟩
    refine ⟨a, by simpa [contains] using hs, ?_⟩
    rw [labelPresent, some_marked_iff]
    exact ⟨a, ha, by simp⟩
  · rintro ⟨a, ha, hga⟩
    rw [labelPresent, some_marked_iff] at hga
    obtain ⟨b, hb, he⟩ := hga
    have hab : b = a := of_decide_eq_true he
    subst b
    exact ⟨a, hb, by simpa [contains] using ha⟩

lemma occupied_balance (s : Tree α) (p : α → Bool) :
    s.internalSum (fun c => tally (c.someMarked p)) + tally (s.someMarked p) =
      s.leafSum (fun a => tally (p a)) + s.internalSum (isUnary p) := by
  induction s with
  | leaf a => simp [internalSum, leafSum, someMarked]
  | fork l r ihl ihr =>
    cases hl : l.someMarked p <;> cases hr : r.someMarked p <;>
      simp [internalSum, leafSum, isUnary, tally, someMarked, hl, hr] at ihl ihr ⊢ <;> omega

lemma crossing_split [DecidableEq α] (s g : Tree α) :
    s.crossingCount g + s.internalSum (fun c => tally (c.someMarked g.labelPresent)) =
      s.internalSum (fun c => g.frontier c.contains) + s.internalSum (fun c => c.dupHere g) := by
  induction s with
  | leaf a => simp [crossingCount, internalSum]
  | fork l r ihl ihr =>
    have he := external_count (fork l r).contains g
    rw [clade_present] at he
    unfold crossingCount at ihl ihr ⊢
    simp only [internalSum]
    omega

lemma terminal_split [DecidableEq α] (s g : Tree α) :
    s.leafSum (fun a => g.frontier (leaf a).contains) +
      s.leafSum (fun a => (leaf a).dupHere g) =
        s.leafSum (fun a => g.hits (fun b => decide (b = a))) := by
  rw [← leaf_sum_add]
  apply leaf_sum_congr
  intro a
  have hd : (leaf a).dupHere g = g.fullForks (leaf a).contains := by
    unfold dupHere fullForks
    congr 1
    funext l r
    simp
  rw [hd, add_comm, full_count]
  congr 1
  funext b
  exact contains_leaf a b

lemma origin_path [DecidableEq α] (s g : Tree α) (ho : s.IsOrigin g) :
    s.pathTotal g + 1 = s.nodeSum (fun c => g.frontier c.contains) := by
  have perNode : ∀ c : Tree α,
      g.enteringEdges c.contains + tally (g.allMarked c.contains) =
        g.frontier c.contains := fun c => entering_frontier c.contains g
  have enteredRoot : g.enteringEdges s.contains = 0 := by
    have h := perNode s
    have hcover := covered_frontier s.contains g ho.1
    simp [ho.1, tally, hcover] at h
    exact h
  have hsource :
      s.nodeSum (fun c => tally (g.allMarked c.contains)) = 1 := by
    cases s with
    | leaf a => simp [nodeSum, tally, ho.1]
    | fork l r =>
      have hproper := ho.2
      have zero (c : Tree α) (h : g.allMarked c.contains = false) :
          tally (g.allMarked c.contains) = 0 := by simp [h, tally]
      have hl := node_sum_zero_of l (all_clades_imp l hproper.1 zero)
      have hr := node_sum_zero_of r (all_clades_imp r hproper.2 zero)
      change l.nodeSum (fun c => tally (g.allMarked c.contains)) +
        r.nodeSum (fun c => tally (g.allMarked c.contains)) +
        tally (g.allMarked (fork l r).contains) = 1
      rw [hl, hr, ho.1]
      rfl
  unfold pathTotal
  rw [enteredRoot, Nat.sub_zero, ← node_sum_congr s perNode, node_sum_add, hsource]

/-- The loss and crossing identity with both repeated-copy and empty-clade corrections. -/
theorem loss_crossing_balance [DecidableEq α] (s g : Tree α)
    (hn : s.labels.Nodup) (ho : s.IsOrigin g) :
    s.lossCount g =
      (s.crossingCount g : ℤ) + s.duplicationCount g -
      ((g.leaves : ℤ) - s.represented g) + s.omitted g := by
  have hCross := crossing_split s g
  have hLeaf := terminal_split s g
  have hCopies := copies_eq_leaves s g hn ho.1
  have hPath := origin_path s g ho
  have hDup := node_sum_eq (fun c => c.dupHere g) s
  have hFront := node_sum_eq (fun c => g.frontier c.contains) s
  have hOcc := occupied_balance s g.labelPresent
  have hnonempty := all_implies_some s.contains g ho.1
  rw [clade_present] at hnonempty
  unfold lossCount duplicationCount represented omitted
  rw [hnonempty] at hOcc
  have hOcc' : s.internalSum (fun c => tally (c.someMarked g.labelPresent)) + 1 =
      s.leafSum (fun a => tally (g.labelPresent a)) + s.internalSum (isUnary g.labelPresent) := by
    simpa [tally] using hOcc
  omega

/-- The number of mixed species leaves over duplication annotations is the number
of extra copies. A fork whose two children both contain the same species is
necessarily a duplication at its LCA image. -/
theorem mixed_terminal_total [DecidableEq α] (s g : Tree α)
    (hn : s.labels.Nodup) (hc : g.allMarked s.contains = true) :
    s.leafSum (fun a => g.retainedForks (fun b => decide (b = a))) +
      s.represented g = g.leaves := by
  unfold represented labelPresent
  rw [← leaf_sum_add, ← copies_eq_leaves s g hn hc]
  exact leaf_sum_congr s (fun a => retained_count (fun b => decide (b = a)) g)

end CrossingCounts.Tree
