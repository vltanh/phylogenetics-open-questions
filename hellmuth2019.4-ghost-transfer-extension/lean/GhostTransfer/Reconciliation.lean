import GhostTransfer.Degrees

namespace GhostTransfer
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def nodeSupport : Node I → S → Prop
  | .plant, _ => True
  | .crown, _ => True
  | .inner v, s => I.Support v.val s
  | .joint t, s => t.val = s
  | .tip t, s => t = s

@[simp] theorem leafTarget_support (s t : S) : I.nodeSupport (I.leafTarget s) t ↔ s = t := by
  unfold leafTarget
  split <;> simp [nodeSupport]

theorem edge_support (a : Arc I) (s : S) :
    I.nodeSupport (I.head a) s → I.nodeSupport (I.tail a) s := by
  cases a with
  | stem => simp [head, tail, nodeSupport]
  | terminal t => simp [head, tail, nodeSupport]
  | ghost t =>
    intro h
    have hl : I.species (I.ghostLeaf t) = s := (I.leafTarget_support _ _).mp h
    exact ⟨I.ghostLeaf t, (I.ghostLeaf_spec t).1, (I.ghostLeaf_spec t).2, hl⟩
  | original v =>
    simp only [tail]
    unfold attachment
    split
    · simp [nodeSupport]
    · rename_i hn
      have hr : v ≠ I.root := fun h => hn (Or.inl h)
      have hc : I.crossed v = false := by cases h : I.crossed v <;> simp_all
      have he : I.VEdge (I.parent v) v := ⟨hr, rfl, hc⟩
      intro h
      by_cases hv : I.event v = .leaf
      · have hl : I.species v = s := by simpa [head, target, hv] using h
        exact ⟨v, hv, Relation.ReflTransGen.single he, hl⟩
      · have hs : I.Support v s := by simpa [head, target, hv, nodeSupport] using h
        exact I.support_mono (Relation.ReflTransGen.single he) hs

theorem reach_support {u v : Node I} (h : I.Reach u v) (s : S) :
    I.nodeSupport v s → I.nodeSupport u s := by
  induction h with
  | refl => exact id
  | @tail v w hp he ih =>
    obtain ⟨a, ha, hb⟩ := he
    intro hs
    apply ih
    rw [← ha]
    exact I.edge_support a s (hb.symm ▸ hs)

theorem tip_reachable_support (u : I.Inner) (s : S)
    (h : I.Reach (.inner u) (.tip s)) : I.Support u.val s :=
  I.reach_support h s rfl

def componentGuard (u : V) : Node I → Prop
  | .plant => False
  | .crown => False
  | .inner v => I.VReach u v.val
  | .joint _ => True
  | .tip _ => True

theorem guard_edge (u : V) (a : Arc I) :
    I.componentGuard u (I.tail a) → I.componentGuard u (I.head a) := by
  cases a with
  | stem => simp [tail, componentGuard]
  | terminal s => simp [head, componentGuard]
  | ghost t =>
    unfold head leafTarget
    split <;> simp [componentGuard]
  | original v =>
    by_cases hv : I.event v = .leaf
    · unfold head target
      rw [dif_pos hv]
      unfold leafTarget
      split <;> simp [componentGuard]
    · simp only [head, target, dif_neg hv, componentGuard, tail]
      unfold attachment
      split
      · simp [componentGuard]
      · rename_i hn
        have hr : v ≠ I.root := fun h => hn (Or.inl h)
        have hc : I.crossed v = false := by cases h : I.crossed v <;> simp_all
        intro hp
        exact hp.tail ⟨hr, rfl, hc⟩

theorem internal_path (u v : I.Inner) (h : I.Reach (.inner u) (.inner v)) :
    I.VReach u.val v.val := by
  have aux : ∀ {x y : Node I}, I.Reach x y → I.componentGuard u.val x → I.componentGuard u.val y := by
    intro x y hp
    induction hp with
    | refl => exact id
    | @tail z w hp he ih =>
      obtain ⟨a, ha, hb⟩ := he
      intro hs
      rw [← hb]
      apply I.guard_edge u.val a
      rw [ha]
      exact ih hs
  exact aux h (I.vrefl u.val)

theorem vertical_into_transfer {u v : V} (h : I.VReach u v)
    (hv : I.crossed v = true) : u = v := by
  cases h with
  | refl => rfl
  | tail hp he => rw [he.2.2] at hv; contradiction

abbrev Position := Sum (Node I) (Arc I)

def PEdge (p q : I.Position) : Prop :=
  ∃ a : Arc I, (p = .inl (I.tail a) ∧ q = .inr a) ∨
    (p = .inr a ∧ q = .inl (I.head a))

def PReach (p q : I.Position) : Prop := Relation.ReflTransGen I.PEdge p q

def phead : I.Position → Node I
  | .inl v => v
  | .inr a => I.head a

def pRank : I.Position → ℕ
  | .inl v => 2 * I.rank v
  | .inr a => I.rank (I.tail a) + I.rank (I.head a)

theorem pedge_rank {p q : I.Position} (h : I.PEdge p q) : I.pRank p < I.pRank q := by
  obtain ⟨a, h | h⟩ := h
  all_goals
    rcases h with ⟨rfl, rfl⟩
    have hh := I.arc_rank a
    simp only [pRank]
    omega

theorem preach_rank {p q : I.Position} (h : I.PReach p q) : I.pRank p ≤ I.pRank q := by
  induction h with
  | refl => exact le_rfl
  | tail hp he ih => exact ih.trans (le_of_lt (I.pedge_rank he))

theorem enter_arc (a : Arc I) : I.PReach (.inl (I.tail a)) (.inr a) :=
  Relation.ReflTransGen.single ⟨a, Or.inl ⟨rfl, rfl⟩⟩

theorem exit_arc (a : Arc I) : I.PReach (.inr a) (.inl (I.head a)) :=
  Relation.ReflTransGen.single ⟨a, Or.inr ⟨rfl, rfl⟩⟩

theorem project_reach {p q : I.Position} (h : I.PReach p q) :
    I.Reach (I.phead p) (I.phead q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hp he ih =>
    obtain ⟨a, h | h⟩ := he
    · rcases h with ⟨rfl, rfl⟩
      exact ih.tail ⟨a, rfl, rfl⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ih

theorem terminal_path (s : S) : I.PReach (.inl (I.leafTarget s)) (.inl (.tip s)) := by
  unfold leafTarget
  split
  · rename_i hs
    exact (I.enter_arc (.terminal ⟨s, hs⟩)).trans (I.exit_arc (.terminal ⟨s, hs⟩))
  · exact Relation.ReflTransGen.refl

def place (v : V) : I.Position :=
  if hl : I.event v = .leaf then .inl (.tip (I.species v))
  else if I.event v = .speciation then .inl (.inner ⟨v, hl⟩)
  else .inr (.original v)

theorem place_head_inner (v : I.Inner) : I.phead (I.place v.val) = .inner v := by
  unfold place
  rw [dif_neg v.property]
  split <;> simp [phead, head, target, v.property]

theorem place_leaf (v : I.Leaf) : I.place v.val = .inl (.tip (I.species v.val)) := by
  simp [place, v.property]

theorem above_own_node (v : I.Inner) : I.PReach (I.place v.val) (.inl (.inner v)) := by
  unfold place
  rw [dif_neg v.property]
  split
  · exact Relation.ReflTransGen.refl
  · simpa [head, target, v.property] using I.exit_arc (.original v.val)

theorem original_to_place (v : V) : I.PReach (.inr (.original v)) (I.place v) := by
  unfold place
  split
  · rename_i hv
    exact (by simpa [head, target, hv] using I.exit_arc (.original v)).trans (I.terminal_path _)
  · rename_i hv
    split
    · simpa [head, target, hv] using I.exit_arc (.original v)
    · exact Relation.ReflTransGen.refl

theorem vertical_reconciliation {u v : V} (h : I.VEdge u v) :
    I.PReach (I.place u) (I.place v) ∧ I.pRank (I.place u) < I.pRank (I.place v) := by
  have hu : I.event u ≠ .leaf := by rw [← h.2.1]; exact I.parent_internal h.1
  let ui : I.Inner := ⟨u, hu⟩
  have ht : I.tail (.original v) = .inner ui :=
    (I.attachment_inner v ui).mpr ⟨h.1, h.2.2, h.2.1⟩
  have ha := I.above_own_node ui
  have hb : I.PReach (.inl (.inner ui)) (.inr (.original v)) := ht ▸ I.enter_arc (.original v)
  have hc := I.original_to_place v
  refine ⟨ha.trans (hb.trans hc), ?_⟩
  have h1 := I.preach_rank ha
  have h2 := I.pedge_rank (p := Sum.inl (.inner ui)) (q := Sum.inr (.original v))
    ⟨.original v, Or.inl ⟨ht.symm, rfl⟩⟩
  have h3 := I.preach_rank hc
  omega

theorem vertical_ancestry {u v : V} (h : Relation.TransGen I.VEdge u v) :
    I.PReach (I.place u) (I.place v) ∧ I.place u ≠ I.place v := by
  have aux : ∀ {x y : V}, Relation.TransGen I.VEdge x y →
      I.PReach (I.place x) (I.place y) ∧ I.pRank (I.place x) < I.pRank (I.place y) := by
    intro x y hp
    induction hp with
    | single he => exact I.vertical_reconciliation he
    | tail hp he ih =>
      have hh := I.vertical_reconciliation he
      exact ⟨ih.1.trans hh.1, ih.2.trans hh.2⟩
  have hh := aux h
  exact ⟨hh.1, fun he => (lt_irrefl _) (he ▸ hh.2)⟩

def Fork (z x y : Node I) : Prop :=
  ∃ a b : Arc I, I.tail a = z ∧ I.tail b = z ∧ I.head a ≠ I.head b ∧
    I.Reach (I.head a) x ∧ I.Reach (I.head b) y

theorem equal_targets_overlap {v w : V} (h : I.target v = I.target w) :
    ∃ s, I.Support v s ∧ I.Support w s := by
  by_cases hv : I.event v = .leaf
  · by_cases hw : I.event w = .leaf
    · have hs : I.species v = I.species w := by
        apply I.leafTarget_injective
        simpa [target, hv, hw] using h
      exact ⟨I.species v, I.support_leaf ⟨v, hv⟩, hs.symm ▸ I.support_leaf ⟨w, hw⟩⟩
    · have hn := I.leafTarget_ne_inner (I.species v) ⟨w, hw⟩
      exact False.elim (hn (by simpa [target, hv, hw] using h))
  · by_cases hw : I.event w = .leaf
    · have hn := I.leafTarget_ne_inner (I.species w) ⟨v, hv⟩
      exact False.elim (hn (by simpa [target, hv, hw] using h.symm))
    · have hvw : v = w := by simpa [target, hv, hw] using h
      obtain ⟨s, hs⟩ := I.support_nonempty v
      exact ⟨s, hs, hvw ▸ hs⟩

theorem speciation_reconciliation (H : I.Observed) {u : V}
    (hu : I.event u = .speciation) :
    ∃ v w, I.VEdge u v ∧ I.VEdge u w ∧
      I.Fork (I.phead (I.place u)) (I.phead (I.place v)) (I.phead (I.place w)) := by
  obtain ⟨v, w, hvr, hvp, hwr, hwp, hsep⟩ := H.speciation u hu
  have hui : I.event u ≠ .leaf := by simp [hu]
  let ui : I.Inner := ⟨u, hui⟩
  have hvc := I.spec_children_vertical hu hvp
  have hwc := I.spec_children_vertical hu hwp
  have hv : I.VEdge u v := ⟨hvr, hvp, hvc⟩
  have hw : I.VEdge u w := ⟨hwr, hwp, hwc⟩
  have ht : I.target v ≠ I.target w := by
    intro he
    obtain ⟨s, hs⟩ := I.equal_targets_overlap he
    exact hsep s hs
  refine ⟨v, w, hv, hw, .original v, .original w, ?_, ?_, ht, ?_, ?_⟩
  · rw [I.place_head_inner ui]
    exact (I.attachment_inner v ui).mpr ⟨hvr, hvc, hvp⟩
  · rw [I.place_head_inner ui]
    exact (I.attachment_inner w ui).mpr ⟨hwr, hwc, hwp⟩
  · exact I.project_reach (I.original_to_place v)
  · exact I.project_reach (I.original_to_place w)

theorem transfer_incomparable (H : I.Observed) (v : I.Transfer) :
    ¬ I.PReach (I.place (I.parent v.val)) (I.place v.val) ∧
    ¬ I.PReach (I.place v.val) (I.place (I.parent v.val)) := by
  have hr := I.transferred_ne_root v.property
  have hu : I.event (I.parent v.val) ≠ .leaf := I.parent_internal hr
  let u : I.Inner := ⟨I.parent v.val, hu⟩
  have hd := I.parent_depth v.val hr
  have hpu := I.place_head_inner u
  constructor
  · intro hp
    have hh := I.project_reach hp
    rw [hpu] at hh
    by_cases hv : I.event v.val = .leaf
    · have hs : I.Support (I.parent v.val) (I.species v.val) :=
        I.tip_reachable_support u _ (by simpa [place, hv, phead] using hh)
      exact H.transfer v.val v.property (I.species v.val) ⟨hs, I.support_leaf ⟨v.val, hv⟩⟩
    · have ht := I.place_head_inner (⟨v.val, hv⟩ : I.Inner)
      rw [ht] at hh
      have he := I.vertical_into_transfer (I.internal_path u ⟨v.val, hv⟩ hh) v.property
      have : I.depth (I.parent v.val) = I.depth v.val := congrArg I.depth he
      omega
  · intro hp
    have hh := I.reach_rank (I.project_reach hp)
    rw [hpu] at hh
    by_cases hv : I.event v.val = .leaf
    · have hm := I.depth_le_max (I.parent v.val)
      simp only [place, dif_pos hv, phead, rank] at hh
      omega
    · rw [I.place_head_inner (⟨v.val, hv⟩ : I.Inner)] at hh
      simp only [rank] at hh
      omega

end
end GhostTransfer
