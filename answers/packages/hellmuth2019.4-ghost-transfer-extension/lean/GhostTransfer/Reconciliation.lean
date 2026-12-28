module

public import GhostTransfer.Degrees

set_option autoImplicit false

@[expose] public section

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def nodeSupport : Node I → S → Prop
  | .plant, _ => True
  | .crown, _ => True
  | .inner v, s => (Support I) v.val s
  | .joint t, s => t.val = s
  | .tip t, s => t = s

omit [Fintype S] in
@[simp] theorem leafTarget_support (s t : S) : (nodeSupport I) ((leafTarget I) s) t ↔ s = t := by
  unfold leafTarget
  split <;> simp [nodeSupport]

omit [Fintype S] in
theorem edge_support (a : Arc I) (s : S) :
    (nodeSupport I) ((head I) a) s → (nodeSupport I) ((tail I) a) s := by
  cases a with
  | stem => simp [head, tail, nodeSupport]
  | terminal t => simp [head, tail, nodeSupport]
  | ghost t =>
    intro h
    have hl : I.species ((ghostLeaf I) t) = s := ((leafTarget_support I) _ _).mp h
    exact ⟨(ghostLeaf I) t, ((ghostLeaf_spec I) t).1, ((ghostLeaf_spec I) t).2, hl⟩
  | original v =>
    simp only [tail]
    unfold attachment
    split
    · simp [nodeSupport]
    · rename_i hn
      have hr : v ≠ I.root := fun h => hn (Or.inl h)
      have hc : I.crossed v = false := by cases h : I.crossed v <;> simp_all
      have he : (VEdge I) (I.parent v) v := ⟨hr, rfl, hc⟩
      intro h
      by_cases hv : I.event v = .leaf
      · have hl : I.species v = s := by simpa [head, target, hv] using h
        exact ⟨v, hv, Relation.ReflTransGen.single he, hl⟩
      · have hs : (Support I) v s := by simpa [head, target, hv, nodeSupport] using h
        exact (support_mono I) (Relation.ReflTransGen.single he) hs

omit [Fintype S] in
theorem reach_support {u v : Node I} (h : (Reach I) u v) (s : S) :
    (nodeSupport I) v s → (nodeSupport I) u s := by
  induction h with
  | refl => exact id
  | @tail v w hp he ih =>
    obtain ⟨a, ha, hb⟩ := he
    intro hs
    apply ih
    rw [← ha]
    exact (edge_support I) a s (hb.symm ▸ hs)

omit [Fintype S] in
/-- `lem:support` A species reached from an internal event lies in its vertical support. -/
theorem tip_reachable_support (u : (Inner I)) (s : S)
    (h : (Reach I) (.inner u) (.tip s)) : (Support I) u.val s :=
  (reach_support I) h s rfl

def componentGuard (u : V) : Node I → Prop
  | .plant => False
  | .crown => False
  | .inner v => (VReach I) u v.val
  | .joint _ => True
  | .tip _ => True

omit [Fintype S] in
theorem guard_edge (u : V) (a : Arc I) :
    (componentGuard I) u ((tail I) a) → (componentGuard I) u ((head I) a) := by
  cases a with
  | stem => simp [tail, componentGuard]
  | terminal s => simp [head, componentGuard]
  | ghost t =>
    simp only [head, leafTarget]
    split <;> simp [componentGuard]
  | original v =>
    by_cases hv : I.event v = .leaf
    · simp only [head, target, dite_eq_left hv]
      unfold leafTarget
      split <;> simp [componentGuard]
    · simp only [head, target, dite_eq_right hv, tail]
      unfold attachment
      split
      · simp [componentGuard]
      · rename_i hn
        have hr : v ≠ I.root := fun h => hn (Or.inl h)
        have hc : I.crossed v = false := by cases h : I.crossed v <;> simp_all
        intro hp
        exact Relation.ReflTransGen.tail (show (VReach I) u (I.parent v) from hp) ⟨hr, rfl, hc⟩

omit [Fintype S] in
/-- `lem:internal` A host path between retained events follows vertical ancestry. -/
theorem internal_path (u v : (Inner I)) (h : (Reach I) (.inner u) (.inner v)) :
    (VReach I) u.val v.val := by
  have aux : ∀ {x y : Node I}, (Reach I) x y → (componentGuard I) u.val x → (componentGuard I) u.val y := by
    intro x y hp
    induction hp with
    | refl => exact id
    | @tail z w hp he ih =>
      obtain ⟨a, ha, hb⟩ := he
      intro hs
      rw [← hb]
      apply (guard_edge I) u.val a
      rw [ha]
      exact ih hs
  exact aux h ((vrefl I) u.val)

omit [Fintype S] [DecidableEq S] in
theorem vertical_into_transfer {u v : V} (h : (VReach I) u v)
    (hv : I.crossed v = true) : u = v := by
  cases h with
  | refl => rfl
  | tail hp he => rw [he.2.2] at hv; contradiction

omit [Fintype S] in
theorem pedge_rank {p q : (Position I)} (h : (PEdge I) p q) : (pRank I) p < (pRank I) q := by
  obtain ⟨a, h | h⟩ := h
  all_goals
    rcases h with ⟨rfl, rfl⟩
    have hh := (arc_rank I) a
    simp only [pRank]
    omega

omit [Fintype S] in
theorem preach_rank {p q : (Position I)} (h : (PReach I) p q) : (pRank I) p ≤ (pRank I) q := by
  induction h with
  | refl => exact le_rfl
  | tail hp he ih => exact ih.trans (le_of_lt ((pedge_rank I) he))

omit [Fintype S] in
theorem enter_arc (a : Arc I) : (PReach I) (.inl ((tail I) a)) (.inr a) :=
  Relation.ReflTransGen.single ⟨a, Or.inl ⟨rfl, rfl⟩⟩

omit [Fintype S] in
theorem exit_arc (a : Arc I) : (PReach I) (.inr a) (.inl ((head I) a)) :=
  Relation.ReflTransGen.single ⟨a, Or.inr ⟨rfl, rfl⟩⟩

omit [Fintype S] in
theorem project_reach {p q : (Position I)} (h : (PReach I) p q) :
    (Reach I) ((phead I) p) ((phead I) q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hp he ih =>
    obtain ⟨a, h | h⟩ := he
    · rcases h with ⟨rfl, rfl⟩
      exact ih.tail ⟨a, rfl, rfl⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ih

omit [Fintype S] in
theorem terminal_path (s : S) : (PReach I) (.inl ((leafTarget I) s)) (.inl (.tip s)) := by
  unfold leafTarget
  split
  · rename_i hs
    exact ((enter_arc I) (.terminal ⟨s, hs⟩)).trans ((exit_arc I) (.terminal ⟨s, hs⟩))
  · exact Relation.ReflTransGen.refl

omit [Fintype S] in
theorem place_head_inner (v : (Inner I)) : (phead I) ((place I) v.val) = .inner v := by
  unfold place
  rw [dite_eq_right v.property]
  split <;> simp [phead, head, target, v.property]

omit [Fintype S] in
theorem place_leaf (v : (Leaf I)) : (place I) v.val = .inl (.tip (I.species v.val)) := by
  simp [place, v.property]

omit [Fintype S] in
theorem above_own_node (v : (Inner I)) : (PReach I) ((place I) v.val) (.inl (.inner v)) := by
  unfold place
  rw [dite_eq_right v.property]
  split
  · exact Relation.ReflTransGen.refl
  · simpa [head, target, v.property] using (exit_arc I) (.original v.val)

omit [Fintype S] in
/-- `lem:position` The original arrival arc leads to its event position. -/
theorem original_to_place (v : V) : (PReach I) (.inr (.original v)) ((place I) v) := by
  unfold place
  split
  · rename_i hv
    refine Relation.ReflTransGen.trans ?_ ((terminal_path I) _)
    simpa [PReach, head, target, hv] using (exit_arc I) (.original v)
  · rename_i hv
    split
    · simpa [head, target, hv] using (exit_arc I) (.original v)
    · exact Relation.ReflTransGen.refl

omit [Fintype S] in
theorem vertical_reconciliation {u v : V} (h : (VEdge I) u v) :
    (PReach I) ((place I) u) ((place I) v) ∧ (pRank I) ((place I) u) < (pRank I) ((place I) v) := by
  have hu : I.event u ≠ .leaf := by rw [← h.2.1]; exact (parent_internal I) h.1
  let ui : (Inner I) := ⟨u, hu⟩
  have ht : (tail I) (.original v) = .inner ui :=
    ((attachment_inner I) v ui).mpr ⟨h.1, h.2.2, h.2.1⟩
  have ha := (above_own_node I) ui
  have hb : (PReach I) (.inl (.inner ui)) (.inr (.original v)) := ht ▸ (enter_arc I) (.original v)
  have hc := (original_to_place I) v
  refine ⟨ha.trans (hb.trans hc), ?_⟩
  have h1 := (preach_rank I) ha
  have h2 := pedge_rank I (p := Sum.inl (.inner ui)) (q := Sum.inr (.original v))
    ⟨.original v, Or.inl ⟨congrArg Sum.inl ht.symm, rfl⟩⟩
  have h3 := (preach_rank I) hc
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)

omit [Fintype S] in
/-- `lem:vertical` Vertical ancestry is strict in the ghost graph. -/
theorem vertical_ancestry {u v : V} (h : Relation.TransGen (VEdge I) u v) :
    (PReach I) ((place I) u) ((place I) v) ∧ (place I) u ≠ (place I) v := by
  have aux : ∀ {x y : V}, Relation.TransGen (VEdge I) x y →
      (PReach I) ((place I) x) ((place I) y) ∧ (pRank I) ((place I) x) < (pRank I) ((place I) y) := by
    intro x y hp
    induction hp with
    | single he => exact (vertical_reconciliation I) he
    | tail hp he ih =>
      have hh := (vertical_reconciliation I) he
      exact ⟨ih.1.trans hh.1, ih.2.trans hh.2⟩
  have hh := aux h
  exact ⟨hh.1, fun he => (lt_irrefl _) (he ▸ hh.2)⟩

omit [Fintype S] in
theorem equal_targets_overlap {v w : V} (h : (target I) v = (target I) w) :
    ∃ s, (Support I) v s ∧ (Support I) w s := by
  by_cases hv : I.event v = .leaf
  · by_cases hw : I.event w = .leaf
    · have hs : I.species v = I.species w := by
        apply (leafTarget_injective I)
        simpa [target, hv, hw] using h
      exact ⟨I.species v, (support_leaf I) ⟨v, hv⟩, hs.symm ▸ (support_leaf I) ⟨w, hw⟩⟩
    · have hn := (leafTarget_ne_inner I) (I.species v) ⟨w, hw⟩
      exact False.elim (hn (by simp [target, hv, hw] at h))
  · by_cases hw : I.event w = .leaf
    · have hn := (leafTarget_ne_inner I) (I.species w) ⟨v, hv⟩
      exact False.elim (hn (by simpa [target, hv, hw] using h.symm))
    · have hvw : v = w := by simpa [target, hv, hw] using h
      obtain ⟨s, hs⟩ := (support_nonempty I) v
      exact ⟨s, hs, hvw ▸ hs⟩

omit [Fintype S] in
/-- `lem:split` Speciation events use distinct successor vertices. -/
theorem speciation_reconciliation (H : (Observed I)) {u : V}
    (hu : I.event u = .speciation) :
    ∃ v w, (VEdge I) u v ∧ (VEdge I) u w ∧
      (Fork I) ((phead I) ((place I) u)) ((phead I) ((place I) v)) ((phead I) ((place I) w)) := by
  obtain ⟨v, w, hvr, hvp, hwr, hwp, hsep⟩ := H.speciation u hu
  have hui : I.event u ≠ .leaf := by simp [hu]
  let ui : (Inner I) := ⟨u, hui⟩
  have hvc := (spec_children_vertical I) hu hvp
  have hwc := (spec_children_vertical I) hu hwp
  have hv : (VEdge I) u v := ⟨hvr, hvp, hvc⟩
  have hw : (VEdge I) u w := ⟨hwr, hwp, hwc⟩
  have ht : (target I) v ≠ (target I) w := by
    intro he
    obtain ⟨s, hs⟩ := (equal_targets_overlap I) he
    exact hsep s hs
  refine ⟨v, w, hv, hw, .original v, .original w, ?_, ?_, ht, ?_, ?_⟩
  · rw [(place_head_inner I) ui]
    exact ((attachment_inner I) v ui).mpr ⟨hvr, hvc, hvp⟩
  · rw [(place_head_inner I) ui]
    exact ((attachment_inner I) w ui).mpr ⟨hwr, hwc, hwp⟩
  · exact (project_reach I) ((original_to_place I) v)
  · exact (project_reach I) ((original_to_place I) w)

omit [Fintype S] in
/-- `lem:cross` The donor and recipient images are incomparable. -/
theorem transfer_incomparable (H : (Observed I)) (v : (Transfer I)) :
    ¬ (PReach I) ((place I) (I.parent v.val)) ((place I) v.val) ∧
    ¬ (PReach I) ((place I) v.val) ((place I) (I.parent v.val)) := by
  have hr := (transferred_ne_root I) v.property
  have hu : I.event (I.parent v.val) ≠ .leaf := (parent_internal I) hr
  let u : (Inner I) := ⟨I.parent v.val, hu⟩
  have hd := I.parent_depth v.val hr
  have hpu := (place_head_inner I) u
  constructor
  · intro hp
    have hh := (project_reach I) hp
    rw [hpu] at hh
    by_cases hv : I.event v.val = .leaf
    · have hs : (Support I) (I.parent v.val) (I.species v.val) :=
        (tip_reachable_support I) u _ (by simpa [place, hv, phead] using hh)
      exact H.transfer v.val v.property (I.species v.val) ⟨hs, (support_leaf I) ⟨v.val, hv⟩⟩
    · have ht := (place_head_inner I) (⟨v.val, hv⟩ : (Inner I))
      rw [ht] at hh
      have he := (vertical_into_transfer I) ((internal_path I) u ⟨v.val, hv⟩ hh) v.property
      have : I.depth (I.parent v.val) = I.depth v.val := congrArg I.depth he
      omega
  · intro hp
    have hh := (reach_rank I) ((project_reach I) hp)
    rw [hpu] at hh
    by_cases hv : I.event v.val = .leaf
    · have hm := (depth_le_max I) (I.parent v.val)
      simp only [place, dite_eq_left hv, phead, rank, u] at hh
      omega
    · rw [(place_head_inner I) (⟨v.val, hv⟩ : (Inner I))] at hh
      simp only [rank, u] at hh
      omega

omit [Fintype S] in
/-- `lem:ghostexact` The species reachable from each ghost-completion position equal its vertical support. -/
theorem ghost_support (u : V) (s : S) :
    (Reach I) ((phead I) ((place I) u)) (.tip s) ↔ Support I u s := by
  constructor
  · intro p
    by_cases h : I.event u = .leaf
    · rw [place_leaf I ⟨u,h⟩] at p
      exact ⟨u,h,.refl,reach_support I p s rfl⟩
    rw [place_head_inner I ⟨u,h⟩] at p
    exact tip_reachable_support I _ _ p
  · rintro ⟨v,l,p,rfl⟩
    have sub : PReach I (place I u) (place I v) := by
      rcases Relation.ReflTransGen.cases_tail p with e|r
      · rw [e]
        exact .refl
      exact (vertical_ancestry I (Relation.TransGen.tail'_iff.mpr r)).1
    rw [place_leaf I ⟨v,l⟩] at sub
    exact project_reach I sub

end
end GhostTransfer
