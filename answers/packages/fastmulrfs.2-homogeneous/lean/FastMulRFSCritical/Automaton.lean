module
public import FastMulRFSCritical.StateDefs

@[expose] public noncomputable section

namespace FastMulRFSCritical

theorem state_count : Fintype.card SplitState = 8 := by decide

theorem state_merge {α : Type*} [DecidableEq α] (A B J : Finset α)
    (s t : Option (GeneTree α)) :
    splitState A B J (prunedFork s t) =
      (splitState A B J s).merge (splitState A B J t) := by
  have e : ∀ x : SplitState, x.merge .empty = x := by decide
  cases s <;> cases t <;> first | rfl | exact (e _).symm

private lemma merge_live :
    ∀ l r : SplitState, l ≠ .empty → r ≠ .empty → l.merge r ≠ .empty := by decide

private lemma merge_good :
    ∀ l r : SplitState, l.merge r ≠ .failure ↔ l ≠ .failure ∧ r ≠ .failure := by decide

private lemma merge_pure :
    ∀ (l r : SplitState) (d : Bool), l ≠ .empty → r ≠ .empty →
      (l.merge r = .pure d ↔ l = .pure d ∧ r = .pure d) := by decide

private lemma merge_clade :
    ∀ (l r : SplitState) (d : Bool), l ≠ .empty → r ≠ .empty →
      ((l.merge r).hasClade d = true ↔
       (l = .pure d ∧ r = .pure d) ∨
       (l.hasClade d = true ∧ r = .pure (!d)) ∨
       (r.hasClade d = true ∧ l = .pure (!d))) := by decide

private lemma fold_live {α : Type*} [DecidableEq α] (A B J : Finset α) (t : GeneTree α) :
    t.foldSplit A B J ≠ .empty := by
  induction t with
  | leaf x => rw [GeneTree.foldSplit, tipState]; split <;> simp
  | fork l r il ir => exact merge_live _ _ il ir

theorem state_allowed {α : Type*} [DecidableEq α] (A B J : Finset α) (t : GeneTree α) :
    splitState A B J (some t) ≠ .failure ↔ t.leaves.toFinset ⊆ (A ∪ B) \ J := by
  rw [splitState]
  induction t with
  | leaf x =>
    rw [GeneTree.foldSplit, tipState, GeneTree.leaves]
    split <;> simp_all
  | fork l r il ir =>
    rw [GeneTree.foldSplit, merge_good, il, ir, GeneTree.leaves,
      Multiset.toFinset_add, Finset.union_subset_iff]

private lemma same_side {α : Type*} [DecidableEq α] (A : Finset α)
    (d : Bool) (l r : Multiset α) :
    (∀ a ∈ l + r, decide (a ∈ A) = d) ↔
      (∀ a ∈ l, decide (a ∈ A) = d) ∧ (∀ a ∈ r, decide (a ∈ A) = d) := by
  simp only [Multiset.mem_add, or_imp, forall_and]

theorem state_pure {α : Type*} [DecidableEq α] (A B J : Finset α) (t : GeneTree α)
    (d : Bool) (allowed : t.leaves.toFinset ⊆ (A ∪ B) \ J) :
    splitState A B J (some t) = .pure d ↔ ∀ a ∈ t.leaves, decide (a ∈ A) = d := by
  rw [splitState]
  induction t with
  | leaf x =>
    have hx : x ∈ (A ∪ B) \ J := allowed (by simp [GeneTree.leaves])
    simp [GeneTree.foldSplit, tipState, hx, GeneTree.leaves]
  | fork l r il ir =>
    rw [GeneTree.leaves, Multiset.toFinset_add, Finset.union_subset_iff] at allowed
    rw [GeneTree.foldSplit, merge_pure _ _ d (fold_live _ _ _ l) (fold_live _ _ _ r),
      il allowed.1, ir allowed.2, GeneTree.leaves, same_side]

private lemma clade_sub {α : Type*} (t : GeneTree α) (c : Multiset α)
    (hc : c ∈ t.leaves :: t.clades) : c ≤ t.leaves := by
  induction t with
  | leaf x =>
    simp [GeneTree.clades] at hc
    exact hc.le
  | fork l r il ir =>
    simp only [GeneTree.clades, List.mem_cons, List.mem_append] at hc
    rw [GeneTree.leaves]
    rcases hc with h | h | h | h | h
    · exact h.le
    · exact h.le.trans (Multiset.le_add_right _ _)
    · exact h.le.trans (Multiset.le_add_left _ _)
    · exact (il (List.mem_cons.mpr (.inr h))).trans (Multiset.le_add_right _ _)
    · exact (ir (List.mem_cons.mpr (.inr h))).trans (Multiset.le_add_left _ _)

private def cluster {α : Type*} [DecidableEq α] (A : Finset α) (d : Bool)
    (t : GeneTree α) : Prop :=
  ∃ c ∈ t.leaves :: t.clades,
    (∀ a ∈ c, decide (a ∈ A) = d) ∧
    (∀ a ∈ t.leaves - c, decide (a ∈ A) = !d)

private lemma cluster_root {α : Type*} [DecidableEq α] (A : Finset α) (d : Bool)
    (t : GeneTree α) (h : ∀ a ∈ t.leaves, decide (a ∈ A) = d) : cluster A d t := by
  exact ⟨_, List.mem_cons_self, h, by simp⟩

private lemma cluster_fork {α : Type*} [DecidableEq α] (A : Finset α) (d : Bool)
    (l r : GeneTree α) :
    cluster A d (.fork l r) ↔
      ((∀ a ∈ l.leaves, decide (a ∈ A) = d) ∧ (∀ a ∈ r.leaves, decide (a ∈ A) = d)) ∨
      (cluster A d l ∧ (∀ a ∈ r.leaves, decide (a ∈ A) = !d)) ∨
      (cluster A d r ∧ (∀ a ∈ l.leaves, decide (a ∈ A) = !d)) := by
  have member (c : Multiset α) :
      c ∈ (GeneTree.fork l r).clades ↔ c ∈ l.leaves :: l.clades ∨ c ∈ r.leaves :: r.clades := by
    simp only [GeneTree.clades, List.mem_cons, List.mem_append]
    tauto
  constructor
  · rintro ⟨c,hc,inC,outC⟩
    rw [List.mem_cons, member] at hc
    rcases hc with rfl | hl | hr
    · exact .inl ((same_side A d l.leaves r.leaves).mp inC)
    · rw [GeneTree.leaves, add_comm, Multiset.add_sub_assoc (clade_sub l c hl), same_side] at outC
      exact .inr (.inl ⟨⟨c,hl,inC,outC.2⟩,outC.1⟩)
    · rw [GeneTree.leaves, Multiset.add_sub_assoc (clade_sub r c hr), same_side] at outC
      exact .inr (.inr ⟨⟨c,hr,inC,outC.2⟩,outC.1⟩)
  · rintro (both | ⟨⟨c,hc,inC,outC⟩,hr⟩ | ⟨⟨c,hc,inC,outC⟩,hl⟩)
    · exact cluster_root A d _ ((same_side A d _ _).mpr both)
    · refine ⟨c,List.mem_cons.mpr (.inr ((member c).mpr (.inl hc))),inC,?_⟩
      rw [GeneTree.leaves, add_comm, Multiset.add_sub_assoc (clade_sub l c hc), same_side]
      exact ⟨hr,outC⟩
    · refine ⟨c,List.mem_cons.mpr (.inr ((member c).mpr (.inr hc))),inC,?_⟩
      rw [GeneTree.leaves, Multiset.add_sub_assoc (clade_sub r c hc), same_side]
      exact ⟨hl,outC⟩

theorem state_clade {α : Type*} [DecidableEq α] (A B J : Finset α) (t : GeneTree α)
    (d : Bool) (allowed : t.leaves.toFinset ⊆ (A ∪ B) \ J) :
    (splitState A B J (some t)).hasClade d = true ↔
      ∃ c ∈ t.leaves :: t.clades,
        (∀ a ∈ c, decide (a ∈ A) = d) ∧
        (∀ a ∈ t.leaves - c, decide (a ∈ A) = !d) := by
  change (t.foldSplit A B J).hasClade d = true ↔ cluster A d t
  induction t with
  | leaf x =>
    have hx : x ∈ (A ∪ B) \ J := allowed (by simp [GeneTree.leaves])
    simp [GeneTree.foldSplit, tipState, hx, SplitState.hasClade, cluster,
      GeneTree.clades, GeneTree.leaves]
  | fork l r il ir =>
    rw [GeneTree.leaves, Multiset.toFinset_add, Finset.union_subset_iff] at allowed
    have pl := state_pure A B J l d allowed.1
    have pr := state_pure A B J r d allowed.2
    have nl := state_pure A B J l (!d) allowed.1
    have nr := state_pure A B J r (!d) allowed.2
    rw [splitState] at pl pr nl nr
    rw [GeneTree.foldSplit, merge_clade _ _ d (fold_live _ _ _ l) (fold_live _ _ _ r),
      pl, pr, nl, nr, il allowed.1, ir allowed.2, cluster_fork]

private lemma pair_order {β : Type*} [DecidableEq β] (l r a b : β)
    (h : ({l,r} : Finset β) = {a,b}) : (l = a ∧ r = b) ∨ (l = b ∧ r = a) := by
  have m (x : β) : x = l ∨ x = r ↔ x = a ∨ x = b := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (show x ∈ ({l,r} : Finset β) ↔ x ∈ ({a,b} : Finset β) by rw [h])
  have xl := m l
  have xr := m r
  have xa := m a
  have xb := m b
  grind

private lemma split_clade {α : Type*} [DecidableEq α] (A B : Finset α) (t : GeneTree α)
    (separate : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    ({A,B} : Finset (Finset α)) ∈ t.splits ↔ ∃ c ∈ t.clades,
      (c.toFinset = A ∧ (t.leaves - c).toFinset = B) ∨
      (c.toFinset = B ∧ (t.leaves - c).toFinset = A) := by
  rw [GeneTree.splits, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨c,hc,eq⟩
    refine ⟨c,hc,?_⟩
    dsimp only at eq
    split at eq
    · exact pair_order _ _ _ _ (Option.some.inj eq)
    · contradiction
  · rintro ⟨c,hc,⟨l,r⟩ | ⟨l,r⟩⟩
    · exact ⟨c,hc,by simp [l,r,separate,ha,hb]⟩
    · exact ⟨c,hc,by simp [l,r,separate.symm,ha,hb,Finset.pair_comm A B]⟩

private lemma parts_cover {α : Type*} [DecidableEq α] (t : GeneTree α)
    (c : Multiset α) (hc : c ∈ t.leaves :: t.clades) :
    c.toFinset ∪ (t.leaves - c).toFinset = t.leaves.toFinset := by
  rw [Finset.union_comm, ← Multiset.toFinset_add, Multiset.sub_add_cancel (clade_sub t c hc)]

private lemma recover_parts {α : Type*} [DecidableEq α] (A B l r : Finset α)
    (hd : Disjoint A B) (union : l ∪ r = A ∪ B)
    (hl : ∀ a ∈ l, a ∈ A) (hr : ∀ a ∈ r, a ∉ A) : l = A ∧ r = B := by
  have cover (a : α) : a ∈ l ∨ a ∈ r ↔ a ∈ A ∨ a ∈ B := by
    rw [← Finset.mem_union, union, Finset.mem_union]
  constructor
  · ext a
    exact ⟨hl a, fun h => ((cover a).mpr (.inl h)).resolve_right (fun g => hr a g h)⟩
  · ext a
    exact ⟨fun h => ((cover a).mp (.inr h)).resolve_left (hr a h),
      fun h => ((cover a).mpr (.inr h)).resolve_left
        (fun g => Finset.disjoint_left.mp hd (hl a g) h)⟩

private lemma no_pure_cover {α : Type*} [DecidableEq α] (A B : Finset α)
    (t : GeneTree α) (hd : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (cover : t.leaves.toFinset = A ∪ B) (d : Bool) :
    ¬ ∀ x ∈ t.leaves, decide (x ∈ A) = d := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have ex : x ∈ t.leaves := by rw [← Multiset.mem_toFinset, cover]; exact Finset.mem_union_left _ hx
  have ey : y ∈ t.leaves := by rw [← Multiset.mem_toFinset, cover]; exact Finset.mem_union_right _ hy
  intro h
  have e := (h x ex).trans (h y ey).symm
  simp [hx,Finset.disjoint_right.mp hd hy] at e

private lemma accepts_clade :
    ∀ s : SplitState, (∀ d, s ≠ .pure d) →
      (s.accepts = true ↔ ∃ d, s.hasClade d = true) := by decide

theorem split_test_exact {α : Type*} [DecidableEq α] (A B : Finset α) (t : GeneTree α)
    (separate : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (cover : t.leaves.toFinset = A ∪ B) :
    (splitState A B ∅ (some t)).accepts = true ↔ ({A,B} : Finset (Finset α)) ∈ t.splits := by
  have allowed : t.leaves.toFinset ⊆ (A ∪ B) \ ∅ := by simp [cover]
  have both (d : Bool) : splitState A B ∅ (some t) ≠ .pure d :=
    fun h => no_pure_cover A B t separate ha hb cover d ((state_pure A B ∅ t d allowed).mp h)
  rw [accepts_clade _ both, split_clade A B t separate ha hb]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨c,hc,inC,outC⟩ := (state_clade A B ∅ t d allowed).mp h
    have union := (parts_cover t c hc).trans cover
    rcases List.mem_cons.mp hc with e | hclade
    · subst c
      exact (no_pure_cover A B t separate ha hb cover d inC).elim
    refine ⟨c,hclade,?_⟩
    cases d
    · obtain ⟨lb,ra⟩ := recover_parts A B (t.leaves - c).toFinset c.toFinset separate
        ((Finset.union_comm _ _).trans union) (by simpa using outC) (by simpa using inC)
      exact .inr ⟨ra,lb⟩
    · exact .inl (recover_parts A B c.toFinset (t.leaves - c).toFinset separate union
        (by simpa using inC) (by simpa using outC))
  · rintro ⟨c,hc,⟨l,r⟩ | ⟨l,r⟩⟩
    · refine ⟨true,(state_clade A B ∅ t true allowed).mpr
        ⟨c,List.mem_cons.mpr (.inr hc),?_,?_⟩⟩
      · intro x hx
        exact decide_eq_true (l ▸ Multiset.mem_toFinset.mpr hx)
      · intro x hx
        exact decide_eq_false (Finset.disjoint_right.mp separate (r ▸ Multiset.mem_toFinset.mpr hx))
    · refine ⟨false,(state_clade A B ∅ t false allowed).mpr
        ⟨c,List.mem_cons.mpr (.inr hc),?_,?_⟩⟩
      · intro x hx
        exact decide_eq_false (Finset.disjoint_right.mp separate (l ▸ Multiset.mem_toFinset.mpr hx))
      · intro x hx
        exact decide_eq_true (r ▸ Multiset.mem_toFinset.mpr hx)

private lemma avoid_forbidden {α : Type*} [DecidableEq α] (A B J : Finset α)
    (t : GeneTree α) (absent : Disjoint J t.leaves.toFinset) :
    splitState A B J (some t) = splitState A B ∅ (some t) := by
  rw [splitState, splitState]
  induction t with
  | leaf a =>
    have ha : a ∉ J := by simpa [GeneTree.leaves] using absent
    simp [GeneTree.foldSplit, tipState, ha]
  | fork l r il ir =>
    rw [GeneTree.leaves, Multiset.toFinset_add, Finset.disjoint_union_right] at absent
    rw [GeneTree.foldSplit, GeneTree.foldSplit, il absent.1, ir absent.2]

theorem state_forbidden {α : Type*} [DecidableEq α] (A B J : Finset α)
    (t : GeneTree α) :
    splitState A B J (some t) =
      if Disjoint J t.leaves.toFinset then splitState A B ∅ (some t) else .failure := by
  split
  · exact avoid_forbidden _ _ _ _ ‹_›
  · rename_i clash
    by_contra good
    have sub := (state_allowed A B J t).mp good
    exact clash (Finset.subset_sdiff.mp sub).2.symm

private lemma sum_alternating {α : Type*} [DecidableEq α] (R : Finset α) :
    (∑ J ∈ R.powerset, (-1 : ℝ)^J.card) = if R = ∅ then 1 else 0 := by
  have eq := congrArg (Int.cast : ℤ → ℝ) (Finset.sum_powerset_neg_one_pow_card (x := R))
  simpa using eq

private lemma sum_exclusions {α : Type*} [DecidableEq α] (A B : Finset α) (t : GeneTree α) :
    (∑ J ∈ (A ∪ B).powerset,
      if (splitState A B J (some t)).accepts then (-1 : ℝ)^J.card else 0) =
      if (splitState A B ∅ (some t)).accepts then
        if (A ∪ B) \ t.leaves.toFinset = ∅ then 1 else 0
      else 0 := by
  by_cases base : (splitState A B ∅ (some t)).accepts = true
  · rw [ite_eq_left base, ← sum_alternating]
    have keep : ((A ∪ B).powerset.filter fun J => Disjoint J t.leaves.toFinset) =
        ((A ∪ B) \ t.leaves.toFinset).powerset := by
      ext J
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset, Finset.subset_sdiff]
    rw [← keep, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro J _
    rw [state_forbidden A B J t]
    by_cases d : Disjoint J t.leaves.toFinset <;> simp [d,base,show SplitState.failure.accepts = false by rfl]
  · rw [ite_eq_right base]
    apply Finset.sum_eq_zero
    intro J _
    rw [state_forbidden A B J t]
    by_cases d : Disjoint J t.leaves.toFinset <;> simp [d,base,show SplitState.failure.accepts = false by rfl]

theorem split_test_inclusion {α : Type*} [DecidableEq α] (A B : Finset α) (t : GeneTree α)
    (separate : Disjoint A B) (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    (∑ J ∈ (A ∪ B).powerset,
      if (splitState A B J (some t)).accepts then (-1 : ℝ)^J.card else 0) =
      if ({A,B} : Finset (Finset α)) ∈ t.splits then 1 else 0 := by
  rw [sum_exclusions]
  by_cases cover : t.leaves.toFinset = A ∪ B
  · simp only [split_test_exact A B t separate ha hb cover, cover, Finset.sdiff_self, ite_true]
  have missing : ({A,B} : Finset (Finset α)) ∉ t.splits := by
    intro h
    obtain ⟨c,hc,p⟩ := (split_clade A B t separate ha hb).mp h
    have part := (parts_cover t c (List.mem_cons.mpr (.inr hc))).symm
    rcases p with ⟨l,r⟩ | ⟨l,r⟩
    · exact cover (by rw [part,l,r])
    · exact cover (by rw [part,l,r,Finset.union_comm])
  rw [ite_eq_right missing]
  split
  · rename_i ok
    have good : splitState A B ∅ (some t) ≠ .failure := by
      intro f
      rw [f] at ok
      contradiction
    have sub := (state_allowed A B ∅ t).mp good
    have gap : (A ∪ B) \ t.leaves.toFinset ≠ ∅ :=
      fun e => cover (Finset.Subset.antisymm (by simpa using sub)
        (Finset.sdiff_eq_empty_iff_subset.mp e))
    rw [ite_eq_right gap]
  · rfl

end FastMulRFSCritical
