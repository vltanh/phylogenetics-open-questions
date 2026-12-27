import Mathlib

-- Source: GhostTransfer/Input.lean

/-! Finite event-labelled trees, with their literal parent map. -/
namespace GhostTransferChallenge
noncomputable section
open scoped Classical
open Finset

inductive Event where
  | leaf | speciation | duplication | transfer
  deriving DecidableEq, Repr

structure Input (V S : Type) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → V
  depth : V → ℕ
  height : V → ℕ
  event : V → Event
  crossed : V → Bool
  species : V → S
  root_parent : parent root = root
  root_depth : depth root = 0
  root_internal : event root ≠ .leaf
  root_vertical : crossed root = false
  parent_depth : ∀ v, v ≠ root → depth (parent v) < depth v
  child_height : ∀ v, v ≠ root → height v < height (parent v)
  leaf_iff : ∀ u, event u = .leaf ↔ ∀ v, v ≠ root → parent v ≠ u
  branching : ∀ u, event u ≠ .leaf →
    2 ≤ ((univ : Finset V).filter fun v => v ≠ root ∧ parent v = u).card
  vertical_child : ∀ u, event u ≠ .leaf →
    ∃ v, v ≠ root ∧ parent v = u ∧ crossed v = false
  transfer_child : ∀ u, event u = .transfer → ∃ v, v ≠ root ∧ parent v = u ∧ crossed v = true
  transfer_source : ∀ v, crossed v = true → event (parent v) = .transfer
  species_surjective : ∀ s, ∃ v, event v = .leaf ∧ species v = s

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def VEdge (u v : V) : Prop := v ≠ I.root ∧ I.parent v = u ∧ I.crossed v = false
def VReach (u v : V) : Prop := Relation.ReflTransGen (VEdge I) u v
def Support (u : V) (s : S) : Prop :=
  ∃ v, I.event v = .leaf ∧ (VReach I) u v ∧ I.species v = s

structure Observed : Prop where
  nonzero : ∃ v, I.crossed v = true
  speciation : ∀ u, I.event u = .speciation →
    ∃ v w, v ≠ I.root ∧ I.parent v = u ∧ w ≠ I.root ∧ I.parent w = u ∧
      (∀ s, ¬ ((Support I) v s ∧ (Support I) w s))
  transfer : ∀ v, I.crossed v = true →
    ∀ s, ¬ ((Support I) (I.parent v) s ∧ (Support I) v s)

abbrev Leaf := {v : V // I.event v = .leaf}
abbrev Inner := {v : V // I.event v ≠ .leaf}
abbrev Transfer := {v : V // I.crossed v = true}
abbrev Child (u : V) := {v : V // v ≠ I.root ∧ I.parent v = u}

theorem transferred_ne_root {v : V} (h : I.crossed v = true) : v ≠ I.root := by
  intro hv
  subst v
  simpa [I.root_vertical] using h

theorem parent_internal {v : V} (h : v ≠ I.root) : I.event (I.parent v) ≠ .leaf := by
  intro hp
  exact (I.leaf_iff (I.parent v)).mp hp v h rfl

theorem vrefl (u : V) : (VReach I) u u := Relation.ReflTransGen.refl

theorem vertical_leaf (u : V) : ∃ v, I.event v = .leaf ∧ (VReach I) u v := by
  have aux : ∀ n, ∀ u : V, I.height u = n →
      ∃ v, I.event v = .leaf ∧ (VReach I) u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu
      by_cases hl : I.event u = .leaf
      · exact ⟨u, hl, (vrefl I) u⟩
      · obtain ⟨v, hv, hp, hc⟩ := I.vertical_child u hl
        have hvn : I.height v < n := by
          rw [← hu, ← hp]
          exact I.child_height v hv
        obtain ⟨w, hw, hpath⟩ := ih (I.height v) hvn v rfl
        exact ⟨w, hw, (Relation.ReflTransGen.single ⟨hv, hp, hc⟩).trans hpath⟩
  exact aux (I.height u) u rfl

def ghostLeaf (t : (Transfer I)) : V := Classical.choose ((vertical_leaf I) (I.parent t.val))

theorem ghostLeaf_spec (t : (Transfer I)) :
    I.event ((ghostLeaf I) t) = .leaf ∧ (VReach I) (I.parent t.val) ((ghostLeaf I) t) :=
  Classical.choose_spec ((vertical_leaf I) (I.parent t.val))

abbrev Occurrence := Sum (Leaf I) (Transfer I)

def label : (Occurrence I) → S
  | .inl v => I.species v.val
  | .inr t => I.species ((ghostLeaf I) t)

def multiplicity (s : S) : ℕ :=
  ((univ : Finset (Occurrence I)).filter fun o => (label I) o = s).card

abbrev Copies (s : S) := {o : (Occurrence I) // (label I) o = s}
abbrev Repeated := {s : S // 2 ≤ (multiplicity I) s}

theorem copies_card (s : S) : Fintype.card ((Copies I) s) = (multiplicity I) s := by
  simp [Copies, multiplicity, Fintype.card_subtype]

theorem multiplicity_positive (s : S) : 0 < (multiplicity I) s := by
  obtain ⟨v, hv, hs⟩ := I.species_surjective s
  apply Finset.card_pos.mpr
  exact ⟨Sum.inl ⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩

theorem single_multiplicity (s : S) (h : ¬ 2 ≤ (multiplicity I) s) :
    (multiplicity I) s = 1 := by
  have := (multiplicity_positive I) s
  omega

theorem support_nonempty (u : V) : ∃ s, (Support I) u s := by
  obtain ⟨v, hv, hp⟩ := (vertical_leaf I) u
  exact ⟨I.species v, v, hv, hp, rfl⟩

theorem observed_species_count (H : (Observed I)) : 2 ≤ Fintype.card S := by
  obtain ⟨v, hv⟩ := H.nonzero
  obtain ⟨s, hs⟩ := (support_nonempty I) (I.parent v)
  obtain ⟨t, ht⟩ := (support_nonempty I) v
  have hst : s ≠ t := by
    intro he
    exact H.transfer v hv s ⟨hs, he.symm ▸ ht⟩
  have hsub : ({s, t} : Finset S) ⊆ univ := Finset.subset_univ _
  simpa [hst] using Finset.card_le_card hsub

theorem support_leaf (v : (Leaf I)) : (Support I) v.val (I.species v.val) :=
  ⟨v.val, v.property, (vrefl I) v.val, rfl⟩

theorem support_mono {u v : V} (h : (VReach I) u v) {s : S}
    (hs : (Support I) v s) : (Support I) u s := by
  obtain ⟨w, hw, hp, hl⟩ := hs
  exact ⟨w, hw, h.trans hp, hl⟩

theorem spec_children_vertical {u v : V} (hu : I.event u = .speciation)
    (hp : I.parent v = u) : I.crossed v = false := by
  cases h : I.crossed v with
  | false => rfl
  | true =>
    have ht := I.transfer_source v h
    rw [hp, hu] at ht
    contradiction

theorem leaf_ne_root (v : (Leaf I)) : v.val ≠ I.root := by
  intro h
  exact I.root_internal (h ▸ v.property)

theorem vreache_depth {u v : V} (h : (VReach I) u v) : I.depth u ≤ I.depth v := by
  induction h with
  | refl => exact le_rfl
  | @tail v w hp he ih =>
    exact ih.trans (Nat.le_of_lt (he.2.1 ▸ I.parent_depth w he.1))

end
end GhostTransferChallenge

-- Source: GhostTransfer/Construction.lean

namespace GhostTransferChallenge
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]

inductive Node (I : Input V S) where
  | plant | crown
  | inner (v : (Inner I))
  | joint (s : (Repeated I))
  | tip (s : S)
  deriving Fintype

instance (I : Input V S) : DecidableEq (Node I) := Classical.typeDecidableEq _

inductive Arc (I : Input V S) where
  | stem
  | original (v : V)
  | ghost (v : (Transfer I))
  | terminal (s : (Repeated I))
  deriving Fintype

instance (I : Input V S) : DecidableEq (Arc I) := Classical.typeDecidableEq _

variable (I : Input V S)

def leafTarget (s : S) : Node I :=
  if h : 2 ≤ (multiplicity I) s then .joint ⟨s, h⟩ else .tip s

def target (v : V) : Node I :=
  if h : I.event v = .leaf then (leafTarget I) (I.species v) else .inner ⟨v, h⟩

def attachment (v : V) : Node I :=
  if h : v = I.root ∨ I.crossed v = true then .crown
  else .inner ⟨I.parent v, (parent_internal I) (fun hv => h (Or.inl hv))⟩

def tail : Arc I → Node I
  | .stem => .plant
  | .original v => (attachment I) v
  | .ghost t => .inner ⟨I.parent t.val, (parent_internal I) ((transferred_ne_root I) t.property)⟩
  | .terminal s => .joint s

def head : Arc I → Node I
  | .stem => .crown
  | .original v => (target I) v
  | .ghost t => (leafTarget I) (I.species ((ghostLeaf I) t))
  | .terminal s => .tip s.val

def Edge (u v : Node I) : Prop := ∃ a : Arc I, (tail I) a = u ∧ (head I) a = v
def Reach (u v : Node I) : Prop := Relation.ReflTransGen (Edge I) u v
def indegree (v : Node I) : ℕ := Fintype.card {a : Arc I // (head I) a = v}
def outdegree (v : Node I) : ℕ := Fintype.card {a : Arc I // (tail I) a = v}

def maxDepth : ℕ := (univ : Finset V).sup I.depth
def rank : Node I → ℕ
  | .plant => 0
  | .crown => 1
  | .inner v => I.depth v.val + 2
  | .joint _ => (maxDepth I) + 3
  | .tip _ => (maxDepth I) + 4

theorem depth_le_max (v : V) : I.depth v ≤ (maxDepth I) :=
  Finset.le_sup (f := I.depth) (Finset.mem_univ v)

@[simp] theorem leafTarget_ne_inner (s : S) (v : (Inner I)) :
    (leafTarget I) s ≠ Node.inner v := by
  unfold leafTarget
  split <;> simp

@[simp] theorem leafTarget_ne_crown (s : S) : (leafTarget I) s ≠ Node.crown := by
  unfold leafTarget
  split <;> simp

@[simp] theorem leafTarget_ne_plant (s : S) : (leafTarget I) s ≠ Node.plant := by
  unfold leafTarget
  split <;> simp

theorem leafTarget_injective : Function.Injective (leafTarget I) := by
  intro s t h
  unfold leafTarget at h
  split at h <;> split at h <;> simp_all

@[simp] theorem target_inner (v : (Inner I)) : (target I) v.val = .inner v := by
  simp [target, v.property]

@[simp] theorem target_leaf (v : (Leaf I)) : (target I) v.val = (leafTarget I) (I.species v.val) := by
  simp [target, v.property]

@[simp] theorem target_eq_inner (v : V) (w : (Inner I)) :
    (target I) v = .inner w ↔ v = w.val := by
  by_cases hv : I.event v = .leaf
  · simp [target, hv]
    intro h
    exact w.property (h ▸ hv)
  · simp only [target, dif_neg hv, Node.inner.injEq, Subtype.ext_iff]

@[simp] theorem target_ne_crown (v : V) : (target I) v ≠ Node.crown := by
  unfold target
  split <;> simp

@[simp] theorem target_ne_plant (v : V) : (target I) v ≠ Node.plant := by
  unfold target
  split <;> simp

@[simp] theorem attachment_ne_plant (v : V) : (attachment I) v ≠ Node.plant := by
  unfold attachment
  split <;> simp

@[simp] theorem attachment_ne_joint (v : V) (s : (Repeated I)) :
    (attachment I) v ≠ Node.joint s := by
  unfold attachment
  split <;> simp

@[simp] theorem attachment_ne_tip (v : V) (s : S) :
    (attachment I) v ≠ Node.tip s := by
  unfold attachment
  split <;> simp

theorem attachment_crown (v : V) :
    (attachment I) v = .crown ↔ v = I.root ∨ I.crossed v = true := by
  unfold attachment
  split <;> simp_all

theorem attachment_inner (v : V) (u : (Inner I)) :
    (attachment I) v = .inner u ↔
      v ≠ I.root ∧ I.crossed v = false ∧ I.parent v = u.val := by
  unfold attachment
  split
  · rename_i h
    constructor
    · intro he
      cases he
    · rintro ⟨hr, hc, hp⟩
      rcases h with h | h
      · exact False.elim (hr h)
      · rw [hc] at h
        contradiction
  · rename_i h
    have hr : v ≠ I.root := fun hh => h (Or.inl hh)
    have hc : I.crossed v = false := by
      cases he : I.crossed v with
      | false => rfl
      | true => exact False.elim (h (Or.inr he))
    simp [hr, hc, Subtype.ext_iff]

theorem rank_leafTarget (s : S) : (maxDepth I) + 3 ≤ (rank I) ((leafTarget I) s) := by
  unfold leafTarget
  split <;> simp [rank]

theorem arc_rank (a : Arc I) : (rank I) ((tail I) a) < (rank I) ((head I) a) := by
  cases a with
  | stem => simp [tail, head, rank]
  | terminal s => simp [tail, head, rank]
  | ghost t =>
    have hd := (depth_le_max I) (I.parent t.val)
    have ht := (rank_leafTarget I) (I.species ((ghostLeaf I) t))
    simp only [tail, head]
    change I.depth (I.parent t.val) + 2 < _
    omega
  | original v =>
    by_cases hv : I.event v = .leaf
    · have ht := (rank_leafTarget I) (I.species v)
      simp only [tail, head, target, dif_pos hv]
      unfold attachment
      split
      · rw [rank]
        omega
      · have hd := (depth_le_max I) (I.parent v)
        change I.depth (I.parent v) + 2 < _
        omega
    · simp only [tail, head, target, dif_neg hv]
      unfold attachment
      split
      · simp [rank]
      · rename_i h
        have hd := I.parent_depth v (fun hh => h (Or.inl hh))
        simp only [rank]
        omega

theorem reach_rank {u v : Node I} (h : (Reach I) u v) : (rank I) u ≤ (rank I) v := by
  induction h with
  | refl => exact le_rfl
  | @tail v w hp he ih =>
    obtain ⟨a, ha, hb⟩ := he
    have hh := (arc_rank I) a
    rw [ha, hb] at hh
    exact ih.trans (le_of_lt hh)

theorem no_cycle (u : Node I) : ¬ Relation.TransGen (Edge I) u u := by
  intro h
  have aux : ∀ {v w : Node I}, Relation.TransGen (Edge I) v w → (rank I) v < (rank I) w := by
    intro v w hp
    induction hp with
    | single he =>
      obtain ⟨a, ha, hb⟩ := he
      simpa [ha, hb] using (arc_rank I) a
    | tail hp he ih =>
      obtain ⟨a, ha, hb⟩ := he
      exact ih.trans (by simpa [ha, hb] using (arc_rank I) a)
  exact (lt_irrefl _) (aux h)

def occurrenceArc : (Occurrence I) → Arc I
  | .inl v => .original v.val
  | .inr t => .ghost t

theorem occurrenceArc_injective : Function.Injective (occurrenceArc I) := by
  intro o p h
  cases o <;> cases p <;> simp_all [occurrenceArc, Subtype.ext_iff]

theorem occurrence_head (o : (Occurrence I)) :
    (head I) ((occurrenceArc I) o) = (leafTarget I) ((label I) o) := by
  cases o with
  | inl v => simp [occurrenceArc, head, label, v.property, target]
  | inr t => rfl

def occurrenceEquiv : (Σ s : S, (Copies I) s) ≃ (Occurrence I) where
  toFun x := x.2.val
  invFun o := ⟨(label I) o, ⟨o, rfl⟩⟩
  left_inv := by
    rintro ⟨s, o, h⟩
    cases h
    rfl
  right_inv _ := rfl

theorem occurrence_sum : (∑ s : S, (multiplicity I) s) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) := by
  have h := Fintype.card_congr (occurrenceEquiv I)
  simpa only [Fintype.card_sigma, (copies_card I), Fintype.card_sum] using h

def reticulation : ℕ := ∑ s : S, ((multiplicity I) s - 1)

theorem reticulation_exact : (reticulation I) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  have he : (reticulation I) + Fintype.card S = ∑ s : S, (multiplicity I) s := by
    calc
      (reticulation I) + Fintype.card S = ∑ s : S, ((multiplicity I) s - 1 + 1) := by
        simp [reticulation, Finset.sum_add_distrib]
      _ = ∑ s : S, (multiplicity I) s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact Nat.sub_add_cancel ((multiplicity_positive I) s)
  rw [(occurrence_sum I)] at he
  omega

theorem hybrid_bound : Fintype.card (Repeated I) ≤ Fintype.card S :=
  Fintype.card_le_of_injective (fun s : (Repeated I) => s.val) Subtype.val_injective

end
end GhostTransferChallenge

-- Source: GhostTransfer/Degrees.lean

namespace GhostTransferChallenge
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

private theorem fibre_one {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (a : A) (b : B)
    (h : ∀ x, f x = b ↔ x = a) : Fintype.card {x : A // f x = b} = 1 := by
  classical
  letI : Unique {x : A // f x = b} :=
    { default := ⟨a, (h a).mpr rfl⟩
      uniq := by
        intro x
        apply Subtype.ext
        exact (h x.val).mp x.property }
  exact Fintype.card_unique

private theorem fibre_zero {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (b : B)
    (h : ∀ x, f x ≠ b) : Fintype.card {x : A // f x = b} = 0 := by
  classical
  letI : IsEmpty {x : A // f x = b} := ⟨fun x => h x.val x.property⟩
  exact Fintype.card_eq_zero

theorem indegree_plant : (indegree I) .plant = 0 := by
  unfold indegree
  apply fibre_zero (head I)
  intro a
  cases a <;> simp [head]

theorem outdegree_plant : (outdegree I) .plant = 1 := by
  unfold outdegree
  apply fibre_one (tail I) .stem
  intro a
  cases a <;> simp [tail]

theorem indegree_crown : (indegree I) .crown = 1 := by
  unfold indegree
  apply fibre_one (head I) .stem
  intro a
  cases a <;> simp [head]

theorem indegree_inner (v : (Inner I)) : (indegree I) (.inner v) = 1 := by
  unfold indegree
  apply fibre_one (head I) (.original v.val)
  intro a
  cases a <;> simp [head]

theorem outdegree_tip (s : S) : (outdegree I) (.tip s) = 0 := by
  unfold outdegree
  apply fibre_zero (tail I)
  intro a
  cases a <;> simp [tail]

theorem outdegree_joint (s : (Repeated I)) : (outdegree I) (.joint s) = 1 := by
  unfold outdegree
  apply fibre_one (tail I) (.terminal s)
  intro a
  cases a <;> simp [tail]

def incomingTargetEquiv (s : S) : (Copies I) s ≃ {a : Arc I // (head I) a = (leafTarget I) s} :=
  Equiv.ofBijective
    (fun o => ⟨(occurrenceArc I) o.val, by rw [(occurrence_head I), o.property]⟩)
    (by
      constructor
      · intro o p h
        apply Subtype.ext
        exact (occurrenceArc_injective I) (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        cases a with
        | stem => exact False.elim ((leafTarget_ne_crown I) s ha.symm)
        | original v =>
          by_cases hv : I.event v = .leaf
          · have hl : I.species v = s := (leafTarget_injective I) (by simpa [head, target, hv] using ha)
            exact ⟨⟨.inl ⟨v, hv⟩, hl⟩, rfl⟩
          · have hh : (leafTarget I) s = .inner ⟨v, hv⟩ := by simpa [head, target, hv] using ha.symm
            exact False.elim ((leafTarget_ne_inner I) s ⟨v, hv⟩ hh)
        | ghost t =>
          have hl : I.species ((ghostLeaf I) t) = s := (leafTarget_injective I) ha
          exact ⟨⟨.inr t, hl⟩, rfl⟩
        | terminal t =>
          simp only [head, leafTarget] at ha
          split at ha
          · contradiction
          · rename_i hs
            have ht : t.val = s := Node.tip.inj ha
            exact False.elim (hs (ht ▸ t.property)))

theorem indegree_target (s : S) : (indegree I) ((leafTarget I) s) = (multiplicity I) s := by
  rw [indegree, ← Fintype.card_congr ((incomingTargetEquiv I) s), (copies_card I)]

theorem indegree_joint (s : (Repeated I)) : (indegree I) (.joint s) = (multiplicity I) s.val := by
  simpa [leafTarget, s.property] using (indegree_target I) s.val

theorem indegree_tip_repeated (s : (Repeated I)) : (indegree I) (.tip s.val) = 1 := by
  unfold indegree
  apply fibre_one (head I) (.terminal s)
  intro a
  cases a with
  | stem => simp [head]
  | terminal t => simp [head, Subtype.ext_iff]
  | ghost t =>
    simp only [head, reduceCtorEq, iff_false]
    unfold leafTarget
    split
    · simp
    · rename_i h
      intro he
      have hl : I.species ((ghostLeaf I) t) = s.val := Node.tip.inj he
      exact h (hl.symm ▸ s.property)
  | original v =>
    simp only [head, reduceCtorEq, iff_false]
    unfold target
    split
    · unfold leafTarget
      split
      · simp
      · rename_i h
        intro he
        have hl : I.species v = s.val := Node.tip.inj he
        exact h (hl.symm ▸ s.property)
    · simp

theorem indegree_tip (s : S) : (indegree I) (.tip s) = 1 := by
  by_cases h : 2 ≤ (multiplicity I) s
  · exact (indegree_tip_repeated I) ⟨s, h⟩
  · have hh := (indegree_target I) s
    simpa [leafTarget, h, (single_multiplicity I) s h] using hh

/-- The sum of the actual indegree excesses of all hybrid vertices. The degree
    theorems show that precisely these `joint` vertices have indegree at least two. -/
def graphReticulation : ℕ := ∑ s : (Repeated I), ((indegree I) (.joint s) - 1)

theorem graph_reticulation_eq : (graphReticulation I) = (reticulation I) := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun s : S => 2 ≤ (multiplicity I) s) (fun s => (multiplicity I) s - 1)
  have hz : (∑ s : {s : S // ¬ 2 ≤ (multiplicity I) s}, ((multiplicity I) s.val - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [(single_multiplicity I) s.val s.property, Nat.sub_self]
  rw [hz, add_zero] at hsplit
  simpa [graphReticulation, reticulation, (indegree_joint I)] using hsplit

theorem graph_reticulation_exact : (graphReticulation I) =
    Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S := by
  rw [(graph_reticulation_eq I), (reticulation_exact I)]

def childArc {u : V} (v : (Child I) u) : Arc I :=
  if h : I.crossed v.val = true then .ghost ⟨v.val, h⟩ else .original v.val

theorem childArc_tail {u : (Inner I)} (v : (Child I) u.val) : (tail I) ((childArc I) v) = .inner u := by
  unfold childArc
  split
  · simp [tail, v.property.2]
  · rename_i hc
    have hcf : I.crossed v.val = false := by cases hh : I.crossed v.val <;> simp_all
    exact ((attachment_inner I) v.val u).mpr ⟨v.property.1, hcf, v.property.2⟩

def outgoingInnerEquiv (u : (Inner I)) : (Child I) u.val ≃ {a : Arc I // (tail I) a = .inner u} :=
  Equiv.ofBijective
    (fun v => ⟨(childArc I) v, (childArc_tail I) v⟩)
    (by
      constructor
      · intro v w h
        have he := congrArg Subtype.val h
        apply Subtype.ext
        change (childArc I) v = (childArc I) w at he
        unfold childArc at he
        split at he <;> split at he <;> simp_all
      · rintro ⟨a, ha⟩
        cases a with
        | stem => simp [tail] at ha
        | terminal s => simp [tail] at ha
        | original v =>
          obtain ⟨hr, hc, hp⟩ := ((attachment_inner I) v u).mp ha
          exact ⟨⟨v, hr, hp⟩, by simp [childArc, hc]⟩
        | ghost t =>
          have hp : I.parent t.val = u.val := by
            have hsub := Node.inner.inj ha
            exact congrArg Subtype.val hsub
          exact ⟨⟨t.val, (transferred_ne_root I) t.property, hp⟩, by simp [childArc, t.property]⟩)

theorem outdegree_inner (u : (Inner I)) :
    (outdegree I) (.inner u) = ((univ : Finset V).filter fun v => v ≠ I.root ∧ I.parent v = u.val).card := by
  rw [outdegree, ← Fintype.card_congr ((outgoingInnerEquiv I) u)]
  simp [Child, Fintype.card_subtype]

theorem inner_branches (u : (Inner I)) : 2 ≤ (outdegree I) (.inner u) := by
  rw [(outdegree_inner I)]
  exact I.branching u.val u.property

theorem crown_branches (H : (Observed I)) : 2 ≤ (outdegree I) .crown := by
  obtain ⟨v, hv⟩ := H.nonzero
  let f : Bool → {a : Arc I // (tail I) a = .crown} := fun b =>
    if b then ⟨.original v, ((attachment_crown I) v).mpr (Or.inr hv)⟩
    else ⟨.original I.root, ((attachment_crown I) I.root).mpr (Or.inl rfl)⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> try rfl
    all_goals
      have he := congrArg Subtype.val h
      simp [f] at he
      exact False.elim ((transferred_ne_root I) hv (by simpa [eq_comm] using he))
  have hc := Fintype.card_le_of_injective f hf
  simpa [outdegree] using hc

theorem nonroot_positive (v : Node I) (h : v ≠ .plant) : 0 < (indegree I) v := by
  cases v with
  | plant => exact False.elim (h rfl)
  | crown => simp [(indegree_crown I)]
  | inner u => simp [(indegree_inner I)]
  | joint s => rw [(indegree_joint I)]; exact (multiplicity_positive I) s.val
  | tip s => simp [(indegree_tip I)]

theorem plant_reaches (v : Node I) : (Reach I) .plant v := by
  have aux : ∀ n, ∀ v : Node I, (rank I) v = n → (Reach I) .plant v := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hv
      by_cases hp : v = .plant
      · subst v
        exact Relation.ReflTransGen.refl
      · have hc := (nonroot_positive I) v hp
        obtain ⟨a⟩ := (Fintype.card_pos_iff.mp hc)
        have hr : (rank I) ((tail I) a.val) < n := by
          have hh := (arc_rank I) a.val
          rw [a.property, hv] at hh
          exact hh
        have ht := ih ((rank I) ((tail I) a.val)) hr ((tail I) a.val) rfl
        exact ht.tail ⟨a.val, rfl, a.property⟩
  exact aux ((rank I) v) v rfl

structure NetworkValid : Prop where
  species_count : 2 ≤ Fintype.card S
  acyclic : ∀ v, ¬ Relation.TransGen (Edge I) v v
  reachable : ∀ v, (Reach I) .plant v
  planted_in : (indegree I) .plant = 0
  planted_out : (outdegree I) .plant = 1
  crown_in : (indegree I) .crown = 1
  crown_out : 2 ≤ (outdegree I) .crown
  inner_in : ∀ v : (Inner I), (indegree I) (.inner v) = 1
  inner_out : ∀ v : (Inner I), 2 ≤ (outdegree I) (.inner v)
  joint_in : ∀ s : (Repeated I), 2 ≤ (indegree I) (.joint s)
  joint_out : ∀ s : (Repeated I), (outdegree I) (.joint s) = 1
  tip_in : ∀ s, (indegree I) (.tip s) = 1
  tip_out : ∀ s, (outdegree I) (.tip s) = 0

theorem network_valid (H : (Observed I)) : (NetworkValid I) :=
  { species_count := (observed_species_count I) H
    acyclic := (no_cycle I)
    reachable := (plant_reaches I)
    planted_in := (indegree_plant I)
    planted_out := (outdegree_plant I)
    crown_in := (indegree_crown I)
    crown_out := (crown_branches I) H
    inner_in := (indegree_inner I)
    inner_out := (inner_branches I)
    joint_in := fun s => by rw [(indegree_joint I)]; exact s.property
    joint_out := (outdegree_joint I)
    tip_in := (indegree_tip I)
    tip_out := (outdegree_tip I) }

end
end GhostTransferChallenge

-- Source: GhostTransfer/Reconciliation.lean

namespace GhostTransferChallenge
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

@[simp] theorem leafTarget_support (s t : S) : (nodeSupport I) ((leafTarget I) s) t ↔ s = t := by
  unfold leafTarget
  split <;> simp [nodeSupport]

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

theorem tip_reachable_support (u : (Inner I)) (s : S)
    (h : (Reach I) (.inner u) (.tip s)) : (Support I) u.val s :=
  (reach_support I) h s rfl

def componentGuard (u : V) : Node I → Prop
  | .plant => False
  | .crown => False
  | .inner v => (VReach I) u v.val
  | .joint _ => True
  | .tip _ => True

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
    · simp only [head, target, dif_pos hv]
      unfold leafTarget
      split <;> simp [componentGuard]
    · simp only [head, target, dif_neg hv, tail]
      unfold attachment
      split
      · simp [componentGuard]
      · rename_i hn
        have hr : v ≠ I.root := fun h => hn (Or.inl h)
        have hc : I.crossed v = false := by cases h : I.crossed v <;> simp_all
        intro hp
        exact Relation.ReflTransGen.tail (show (VReach I) u (I.parent v) from hp) ⟨hr, rfl, hc⟩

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

theorem vertical_into_transfer {u v : V} (h : (VReach I) u v)
    (hv : I.crossed v = true) : u = v := by
  cases h with
  | refl => rfl
  | tail hp he => rw [he.2.2] at hv; contradiction

abbrev Position := Sum (Node I) (Arc I)

def PEdge (p q : (Position I)) : Prop :=
  ∃ a : Arc I, (p = .inl ((tail I) a) ∧ q = .inr a) ∨
    (p = .inr a ∧ q = .inl ((head I) a))

def PReach (p q : (Position I)) : Prop := Relation.ReflTransGen (PEdge I) p q

def phead : (Position I) → Node I
  | .inl v => v
  | .inr a => (head I) a

def pRank : (Position I) → ℕ
  | .inl v => 2 * (rank I) v
  | .inr a => (rank I) ((tail I) a) + (rank I) ((head I) a)

theorem pedge_rank {p q : (Position I)} (h : (PEdge I) p q) : (pRank I) p < (pRank I) q := by
  obtain ⟨a, h | h⟩ := h
  all_goals
    rcases h with ⟨rfl, rfl⟩
    have hh := (arc_rank I) a
    simp only [pRank]
    omega

theorem preach_rank {p q : (Position I)} (h : (PReach I) p q) : (pRank I) p ≤ (pRank I) q := by
  induction h with
  | refl => exact le_rfl
  | tail hp he ih => exact ih.trans (le_of_lt ((pedge_rank I) he))

theorem enter_arc (a : Arc I) : (PReach I) (.inl ((tail I) a)) (.inr a) :=
  Relation.ReflTransGen.single ⟨a, Or.inl ⟨rfl, rfl⟩⟩

theorem exit_arc (a : Arc I) : (PReach I) (.inr a) (.inl ((head I) a)) :=
  Relation.ReflTransGen.single ⟨a, Or.inr ⟨rfl, rfl⟩⟩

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

theorem terminal_path (s : S) : (PReach I) (.inl ((leafTarget I) s)) (.inl (.tip s)) := by
  unfold leafTarget
  split
  · rename_i hs
    exact ((enter_arc I) (.terminal ⟨s, hs⟩)).trans ((exit_arc I) (.terminal ⟨s, hs⟩))
  · exact Relation.ReflTransGen.refl

def place (v : V) : (Position I) :=
  if hl : I.event v = .leaf then .inl (.tip (I.species v))
  else if I.event v = .speciation then .inl (.inner ⟨v, hl⟩)
  else .inr (.original v)

theorem place_head_inner (v : (Inner I)) : (phead I) ((place I) v.val) = .inner v := by
  unfold place
  rw [dif_neg v.property]
  split <;> simp [phead, head, target, v.property]

theorem place_leaf (v : (Leaf I)) : (place I) v.val = .inl (.tip (I.species v.val)) := by
  simp [place, v.property]

theorem above_own_node (v : (Inner I)) : (PReach I) ((place I) v.val) (.inl (.inner v)) := by
  unfold place
  rw [dif_neg v.property]
  split
  · exact Relation.ReflTransGen.refl
  · simpa [head, target, v.property] using (exit_arc I) (.original v.val)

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

def Fork (z x y : Node I) : Prop :=
  ∃ a b : Arc I, (tail I) a = z ∧ (tail I) b = z ∧ (head I) a ≠ (head I) b ∧
    (Reach I) ((head I) a) x ∧ (Reach I) ((head I) b) y

theorem equal_targets_overlap {v w : V} (h : (target I) v = (target I) w) :
    ∃ s, (Support I) v s ∧ (Support I) w s := by
  by_cases hv : I.event v = .leaf
  · by_cases hw : I.event w = .leaf
    · have hs : I.species v = I.species w := by
        apply (leafTarget_injective I)
        simpa [target, hv, hw] using h
      exact ⟨I.species v, (support_leaf I) ⟨v, hv⟩, hs.symm ▸ (support_leaf I) ⟨w, hw⟩⟩
    · have hn := (leafTarget_ne_inner I) (I.species v) ⟨w, hw⟩
      exact False.elim (hn (by simpa [target, hv, hw] using h))
  · by_cases hw : I.event w = .leaf
    · have hn := (leafTarget_ne_inner I) (I.species w) ⟨v, hv⟩
      exact False.elim (hn (by simpa [target, hv, hw] using h.symm))
    · have hvw : v = w := by simpa [target, hv, hw] using h
      obtain ⟨s, hs⟩ := (support_nonempty I) v
      exact ⟨s, hs, hvw ▸ hs⟩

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
      simp only [place, dif_pos hv, phead, rank, u] at hh
      omega
    · rw [(place_head_inner I) (⟨v.val, hv⟩ : (Inner I))] at hh
      simp only [rank, u] at hh
      omega

end
end GhostTransferChallenge

-- Source: GhostTransfer/Timing.lean

namespace GhostTransferChallenge
noncomputable section
open scoped Classical
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def geneTime (v : V) : ℚ :=
  if I.event v = .leaf then 2 * ((maxDepth I) : ℚ) + 5 else 2 * (I.depth v : ℚ) + 2

def nodeTime : Node I → ℚ
  | .plant => -1
  | .crown => 0
  | .inner v => 2 * (I.depth v.val : ℚ) + 2 +
      if I.event v.val = .speciation then 0 else 1/2
  | .joint _ => 2 * ((maxDepth I) : ℚ) + 4
  | .tip _ => 2 * ((maxDepth I) : ℚ) + 5

def Inside (a : Arc I) (t : ℚ) : Prop := (nodeTime I) ((tail I) a) < t ∧ t < (nodeTime I) ((head I) a)

theorem inner_time_bounds (v : (Inner I)) :
    2 * (I.depth v.val : ℚ) + 2 ≤ (nodeTime I) (.inner v) ∧
    (nodeTime I) (.inner v) ≤ 2 * (I.depth v.val : ℚ) + 5/2 := by
  rw [nodeTime]
  split <;> constructor <;> linarith

theorem target_time_bound (s : S) :
    2 * ((maxDepth I) : ℚ) + 4 ≤ (nodeTime I) ((leafTarget I) s) := by
  unfold leafTarget
  split <;> simp only [nodeTime] <;> linarith

theorem attachment_time_lt {v : V} (hv : I.event v ≠ .leaf) :
    (nodeTime I) ((attachment I) v) < 2 * (I.depth v : ℚ) + 2 := by
  unfold attachment
  split
  · simp only [nodeTime]
    have hn : (0 : ℚ) ≤ I.depth v := by positivity
    linarith
  · rename_i h
    have hr : v ≠ I.root := fun hh => h (Or.inl hh)
    have hd : (I.depth (I.parent v) : ℚ) + 1 ≤ I.depth v := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
    have hb := ((inner_time_bounds I) ⟨I.parent v, (parent_internal I) hr⟩).2
    linarith

theorem arc_dated (a : Arc I) : (nodeTime I) ((tail I) a) < (nodeTime I) ((head I) a) := by
  cases a with
  | stem => norm_num [tail, head, nodeTime]
  | terminal s => simp only [tail, head, nodeTime]; linarith
  | ghost t =>
    have hp := ((inner_time_bounds I)
      ⟨I.parent t.val, (parent_internal I) ((transferred_ne_root I) t.property)⟩).2
    have hm : (I.depth (I.parent t.val) : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) _
    have ht := (target_time_bound I) (I.species ((ghostLeaf I) t))
    change (nodeTime I) (.inner _) < (nodeTime I) ((leafTarget I) _)
    linarith
  | original v =>
    by_cases hv : I.event v = .leaf
    · have ht := (target_time_bound I) (I.species v)
      simp only [tail, head, target, dif_pos hv]
      unfold attachment
      split
      · rw [nodeTime]
        have hm : (0 : ℚ) ≤ (maxDepth I) := by positivity
        linarith
      · rename_i h
        have hr : v ≠ I.root := fun hh => h (Or.inl hh)
        have hp := ((inner_time_bounds I) ⟨I.parent v, (parent_internal I) hr⟩).2
        have hm : (I.depth (I.parent v) : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) _
        linarith
    · have h1 := (attachment_time_lt I) hv
      have h2 := ((inner_time_bounds I) ⟨v, hv⟩).1
      simpa only [tail, head, target, dif_neg hv] using lt_of_lt_of_le h1 h2

theorem gene_edge_dated {u v : V} (hr : v ≠ I.root) (hp : I.parent v = u) :
    (geneTime I) u < (geneTime I) v := by
  have hui : I.event u ≠ .leaf := by rw [← hp]; exact (parent_internal I) hr
  have hd : (I.depth u : ℚ) + 1 ≤ I.depth v := by
    rw [← hp]
    exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
  have hm : (I.depth u : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) u
  unfold geneTime
  rw [if_neg hui]
  split <;> linarith

theorem event_inside {v : V} (hv : I.event v ≠ .leaf)
    (hs : I.event v ≠ .speciation) : (Inside I) (.original v) ((geneTime I) v) := by
  have hl := (attachment_time_lt I) hv
  constructor
  · simpa [tail, geneTime, hv] using hl
  · norm_num [head, target, hv, nodeTime, hs, geneTime]

theorem speciation_time {v : V} (hv : I.event v = .speciation) :
    (geneTime I) v = (nodeTime I) ((phead I) ((place I) v)) := by
  simp [geneTime, place, hv, phead, nodeTime]

theorem leaf_time (v : (Leaf I)) :
    (geneTime I) v.val = (nodeTime I) (.tip (I.species v.val)) := by
  simp [geneTime, v.property, nodeTime]

theorem transfer_landing_overlap (v : (Transfer I)) :
    (Inside I) (.original (I.parent v.val)) ((geneTime I) (I.parent v.val)) ∧
    (Inside I) (.original v.val) ((geneTime I) (I.parent v.val)) := by
  have hr := (transferred_ne_root I) v.property
  have hu := I.transfer_source v.val v.property
  have hui : I.event (I.parent v.val) ≠ .leaf := by simp [hu]
  have hus : I.event (I.parent v.val) ≠ .speciation := by simp [hu]
  refine ⟨(event_inside I) hui hus, ?_, ?_⟩
  · have hc : (attachment I) v.val = .crown := ((attachment_crown I) v.val).mpr (Or.inr v.property)
    simp only [tail, hc, nodeTime, geneTime, if_neg hui]
    have hn : (0 : ℚ) ≤ I.depth (I.parent v.val) := by positivity
    linarith
  · have hm : (I.depth (I.parent v.val) : ℚ) ≤ (maxDepth I) := by exact_mod_cast (depth_le_max I) _
    have hd : (I.depth (I.parent v.val) : ℚ) + 1 ≤ I.depth v.val := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v.val hr))
    by_cases hv : I.event v.val = .leaf
    · have ht := (target_time_bound I) (I.species v.val)
      simp only [geneTime, if_neg hui, head, target, dif_pos hv]
      linarith
    · have ht := ((inner_time_bounds I) ⟨v.val, hv⟩).1
      simp only [geneTime, if_neg hui, head, target, dif_neg hv]
      linarith

structure ReconciliationValid : Prop where
  leaves : ∀ v : (Leaf I), (place I) v.val = .inl (.tip (I.species v.val))
  speciations : ∀ u, I.event u = .speciation →
    ∃ v w, (VEdge I) u v ∧ (VEdge I) u w ∧
      (Fork I) ((phead I) ((place I) u)) ((phead I) ((place I) v)) ((phead I) ((place I) w))
  arcs : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → (place I) v = .inr (.original v)
  ancestry : ∀ u v, Relation.TransGen (VEdge I) u v →
    (PReach I) ((place I) u) ((place I) v) ∧ (place I) u ≠ (place I) v
  transfers : ∀ v : (Transfer I),
    ¬ (PReach I) ((place I) (I.parent v.val)) ((place I) v.val) ∧
    ¬ (PReach I) ((place I) v.val) ((place I) (I.parent v.val))
  species_dates : ∀ a, (nodeTime I) ((tail I) a) < (nodeTime I) ((head I) a)
  gene_dates : ∀ u v, v ≠ I.root → I.parent v = u → (geneTime I) u < (geneTime I) v
  spec_dates : ∀ v, I.event v = .speciation → (geneTime I) v = (nodeTime I) ((phead I) ((place I) v))
  leaf_dates : ∀ v : (Leaf I), (geneTime I) v.val = (nodeTime I) (.tip (I.species v.val))
  arc_dates : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → (Inside I) (.original v) ((geneTime I) v)
  landing_dates : ∀ v : (Transfer I),
    (Inside I) (.original (I.parent v.val)) ((geneTime I) (I.parent v.val)) ∧
    (Inside I) (.original v.val) ((geneTime I) (I.parent v.val))

theorem reconciliation_valid (H : (Observed I)) : (ReconciliationValid I) :=
  { leaves := (place_leaf I)
    speciations := fun _ h => (speciation_reconciliation I) H h
    arcs := fun v hv hs => by simp [place, hv, hs]
    ancestry := fun _ _ h => (vertical_ancestry I) h
    transfers := (transfer_incomparable I) H
    species_dates := (arc_dated I)
    gene_dates := fun _ _ h p => (gene_edge_dated I) h p
    spec_dates := fun _ h => (speciation_time I) h
    leaf_dates := (leaf_time I)
    arc_dates := fun _ h s => (event_inside I) h s
    landing_dates := (transfer_landing_overlap I) }

theorem universal_extension (H : (Observed I)) :
    (NetworkValid I) ∧ (ReconciliationValid I) ∧
    Fintype.card (Repeated I) ≤ Fintype.card S ∧
    (graphReticulation I) = Fintype.card (Leaf I) + Fintype.card (Transfer I) - Fintype.card S :=
  ⟨(network_valid I) H, (reconciliation_valid I) H, (hybrid_bound I), (graph_reticulation_exact I)⟩

end
end GhostTransferChallenge
