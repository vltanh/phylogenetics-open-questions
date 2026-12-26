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
def VReach (u v : V) : Prop := Relation.ReflTransGen I.VEdge u v
def Support (u : V) (s : S) : Prop :=
  ∃ v, I.event v = .leaf ∧ I.VReach u v ∧ I.species v = s

structure Observed : Prop where
  nonzero : ∃ v, I.crossed v = true
  speciation : ∀ u, I.event u = .speciation →
    ∃ v w, v ≠ I.root ∧ I.parent v = u ∧ w ≠ I.root ∧ I.parent w = u ∧
      (∀ s, ¬ (I.Support v s ∧ I.Support w s))
  transfer : ∀ v, I.crossed v = true →
    ∀ s, ¬ (I.Support (I.parent v) s ∧ I.Support v s)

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

theorem vrefl (u : V) : I.VReach u u := Relation.ReflTransGen.refl

theorem vertical_leaf (u : V) : ∃ v, I.event v = .leaf ∧ I.VReach u v := by
  have aux : ∀ n, ∀ u : V, I.height u = n →
      ∃ v, I.event v = .leaf ∧ I.VReach u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu
      by_cases hl : I.event u = .leaf
      · exact ⟨u, hl, I.vrefl u⟩
      · obtain ⟨v, hv, hp, hc⟩ := I.vertical_child u hl
        have hvn : I.height v < n := by
          rw [← hu, ← hp]
          exact I.child_height v hv
        obtain ⟨w, hw, hpath⟩ := ih (I.height v) hvn v rfl
        exact ⟨w, hw, (Relation.ReflTransGen.single ⟨hv, hp, hc⟩).trans hpath⟩
  exact aux (I.height u) u rfl

def ghostLeaf (t : I.Transfer) : V := Classical.choose (I.vertical_leaf (I.parent t.val))

theorem ghostLeaf_spec (t : I.Transfer) :
    I.event (I.ghostLeaf t) = .leaf ∧ I.VReach (I.parent t.val) (I.ghostLeaf t) :=
  Classical.choose_spec (I.vertical_leaf (I.parent t.val))

abbrev Occurrence := Sum I.Leaf I.Transfer

def label : I.Occurrence → S
  | .inl v => I.species v.val
  | .inr t => I.species (I.ghostLeaf t)

def multiplicity (s : S) : ℕ :=
  ((univ : Finset I.Occurrence).filter fun o => I.label o = s).card

abbrev Copies (s : S) := {o : I.Occurrence // I.label o = s}
abbrev Repeated := {s : S // 2 ≤ I.multiplicity s}

theorem copies_card (s : S) : Fintype.card (I.Copies s) = I.multiplicity s := by
  simp [Copies, multiplicity, Fintype.card_subtype]

theorem multiplicity_positive (s : S) : 0 < I.multiplicity s := by
  obtain ⟨v, hv, hs⟩ := I.species_surjective s
  apply Finset.card_pos.mpr
  exact ⟨Sum.inl ⟨v, hv⟩, by simp [label, hs]⟩

theorem single_multiplicity (s : S) (h : ¬ 2 ≤ I.multiplicity s) :
    I.multiplicity s = 1 := by
  have := I.multiplicity_positive s
  omega

theorem support_nonempty (u : V) : ∃ s, I.Support u s := by
  obtain ⟨v, hv, hp⟩ := I.vertical_leaf u
  exact ⟨I.species v, v, hv, hp, rfl⟩

theorem observed_species_count (H : I.Observed) : 2 ≤ Fintype.card S := by
  obtain ⟨v, hv⟩ := H.nonzero
  obtain ⟨s, hs⟩ := I.support_nonempty (I.parent v)
  obtain ⟨t, ht⟩ := I.support_nonempty v
  have hst : s ≠ t := by
    intro he
    exact H.transfer v hv s ⟨hs, he.symm ▸ ht⟩
  have hsub : ({s, t} : Finset S) ⊆ univ := Finset.subset_univ _
  simpa [hst] using Finset.card_le_card hsub

theorem support_leaf (v : I.Leaf) : I.Support v.val (I.species v.val) :=
  ⟨v.val, v.property, I.vrefl v.val, rfl⟩

theorem support_mono {u v : V} (h : I.VReach u v) {s : S}
    (hs : I.Support v s) : I.Support u s := by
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

theorem leaf_ne_root (v : I.Leaf) : v.val ≠ I.root := by
  intro h
  exact I.root_internal (h ▸ v.property)

theorem vreache_depth {u v : V} (h : I.VReach u v) : I.depth u ≤ I.depth v := by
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
  | inner (v : I.Inner)
  | joint (s : I.Repeated)
  | tip (s : S)
  deriving DecidableEq, Fintype

inductive Arc (I : Input V S) where
  | stem
  | original (v : V)
  | ghost (v : I.Transfer)
  | terminal (s : I.Repeated)
  deriving DecidableEq, Fintype

variable (I : Input V S)

def leafTarget (s : S) : Node I :=
  if h : 2 ≤ I.multiplicity s then .joint ⟨s, h⟩ else .tip s

def target (v : V) : Node I :=
  if h : I.event v = .leaf then I.leafTarget (I.species v) else .inner ⟨v, h⟩

def attachment (v : V) : Node I :=
  if h : v = I.root ∨ I.crossed v = true then .crown
  else .inner ⟨I.parent v, I.parent_internal (fun hv => h (Or.inl hv))⟩

def tail : Arc I → Node I
  | .stem => .plant
  | .original v => I.attachment v
  | .ghost t => .inner ⟨I.parent t.val, I.parent_internal (I.transferred_ne_root t.property)⟩
  | .terminal s => .joint s

def head : Arc I → Node I
  | .stem => .crown
  | .original v => I.target v
  | .ghost t => I.leafTarget (I.species (I.ghostLeaf t))
  | .terminal s => .tip s.val

def Edge (u v : Node I) : Prop := ∃ a : Arc I, I.tail a = u ∧ I.head a = v
def Reach (u v : Node I) : Prop := Relation.ReflTransGen I.Edge u v
def indegree (v : Node I) : ℕ := Fintype.card {a : Arc I // I.head a = v}
def outdegree (v : Node I) : ℕ := Fintype.card {a : Arc I // I.tail a = v}

def maxDepth : ℕ := (univ : Finset V).sup I.depth
def rank : Node I → ℕ
  | .plant => 0
  | .crown => 1
  | .inner v => I.depth v.val + 2
  | .joint _ => I.maxDepth + 3
  | .tip _ => I.maxDepth + 4

theorem depth_le_max (v : V) : I.depth v ≤ I.maxDepth :=
  Finset.le_sup (f := I.depth) (Finset.mem_univ v)

@[simp] theorem leafTarget_ne_inner (s : S) (v : I.Inner) :
    I.leafTarget s ≠ Node.inner v := by
  unfold leafTarget
  split <;> simp

@[simp] theorem leafTarget_ne_crown (s : S) : I.leafTarget s ≠ Node.crown := by
  unfold leafTarget
  split <;> simp

@[simp] theorem leafTarget_ne_plant (s : S) : I.leafTarget s ≠ Node.plant := by
  unfold leafTarget
  split <;> simp

theorem leafTarget_injective : Function.Injective I.leafTarget := by
  intro s t h
  unfold leafTarget at h
  split at h <;> split at h <;> simp_all

@[simp] theorem target_inner (v : I.Inner) : I.target v.val = .inner v := by
  simp [target, v.property]

@[simp] theorem target_leaf (v : I.Leaf) : I.target v.val = I.leafTarget (I.species v.val) := by
  simp [target, v.property]

@[simp] theorem target_eq_inner (v : V) (w : I.Inner) :
    I.target v = .inner w ↔ v = w.val := by
  by_cases hv : I.event v = .leaf
  · simp [target, hv]
    intro h
    exact w.property (h ▸ hv)
  · simp only [target, dif_neg hv, Node.inner.injEq, Subtype.mk.injEq]

@[simp] theorem target_ne_crown (v : V) : I.target v ≠ Node.crown := by
  unfold target
  split <;> simp

@[simp] theorem target_ne_plant (v : V) : I.target v ≠ Node.plant := by
  unfold target
  split <;> simp

@[simp] theorem attachment_ne_plant (v : V) : I.attachment v ≠ Node.plant := by
  unfold attachment
  split <;> simp

@[simp] theorem attachment_ne_joint (v : V) (s : I.Repeated) :
    I.attachment v ≠ Node.joint s := by
  unfold attachment
  split <;> simp

@[simp] theorem attachment_ne_tip (v : V) (s : S) :
    I.attachment v ≠ Node.tip s := by
  unfold attachment
  split <;> simp

theorem attachment_crown (v : V) :
    I.attachment v = .crown ↔ v = I.root ∨ I.crossed v = true := by
  unfold attachment
  split <;> simp_all

theorem attachment_inner (v : V) (u : I.Inner) :
    I.attachment v = .inner u ↔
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

theorem rank_leafTarget (s : S) : I.maxDepth + 3 ≤ I.rank (I.leafTarget s) := by
  unfold leafTarget
  split <;> simp [rank]

theorem arc_rank (a : Arc I) : I.rank (I.tail a) < I.rank (I.head a) := by
  cases a with
  | stem => simp [tail, head, rank]
  | terminal s => simp [tail, head, rank]
  | ghost t =>
    have hd := I.depth_le_max (I.parent t.val)
    have ht := I.rank_leafTarget (I.species (I.ghostLeaf t))
    simp only [tail, head, rank]
    omega
  | original v =>
    by_cases hv : I.event v = .leaf
    · have ht := I.rank_leafTarget (I.species v)
      simp only [tail, head, target, dif_pos hv]
      unfold attachment
      split
      · simp only [rank]
        omega
      · have hd := I.depth_le_max (I.parent v)
        simp only [rank]
        omega
    · simp only [tail, head, target, dif_neg hv]
      unfold attachment
      split
      · simp [rank]
      · rename_i h
        have hd := I.parent_depth v (fun hh => h (Or.inl hh))
        simp only [rank]
        omega

theorem reach_rank {u v : Node I} (h : I.Reach u v) : I.rank u ≤ I.rank v := by
  induction h with
  | refl => exact le_rfl
  | @tail v w hp he ih =>
    obtain ⟨a, ha, hb⟩ := he
    have hh := I.arc_rank a
    rw [ha, hb] at hh
    exact ih.trans (le_of_lt hh)

theorem no_cycle (u : Node I) : ¬ Relation.TransGen I.Edge u u := by
  intro h
  have aux : ∀ {v w : Node I}, Relation.TransGen I.Edge v w → I.rank v < I.rank w := by
    intro v w hp
    induction hp with
    | single he =>
      obtain ⟨a, ha, hb⟩ := he
      simpa [ha, hb] using I.arc_rank a
    | tail hp he ih =>
      obtain ⟨a, ha, hb⟩ := he
      exact ih.trans (by simpa [ha, hb] using I.arc_rank a)
  exact (lt_irrefl _) (aux h)

def occurrenceArc : I.Occurrence → Arc I
  | .inl v => .original v.val
  | .inr t => .ghost t

theorem occurrenceArc_injective : Function.Injective I.occurrenceArc := by
  intro o p h
  cases o <;> cases p <;> simp_all [occurrenceArc]

theorem occurrence_head (o : I.Occurrence) :
    I.head (I.occurrenceArc o) = I.leafTarget (I.label o) := by
  cases o with
  | inl v => simp [occurrenceArc, head, label, v.property, target]
  | inr t => rfl

def occurrenceEquiv : (Σ s : S, I.Copies s) ≃ I.Occurrence where
  toFun x := x.2.val
  invFun o := ⟨I.label o, ⟨o, rfl⟩⟩
  left_inv := by
    rintro ⟨s, o, h⟩
    cases h
    rfl
  right_inv _ := rfl

theorem occurrence_sum : (∑ s : S, I.multiplicity s) =
    Fintype.card I.Leaf + Fintype.card I.Transfer := by
  have h := Fintype.card_congr I.occurrenceEquiv
  simpa only [Fintype.card_sigma, I.copies_card, Fintype.card_sum] using h

def reticulation : ℕ := ∑ s : S, (I.multiplicity s - 1)

theorem reticulation_exact : I.reticulation =
    Fintype.card I.Leaf + Fintype.card I.Transfer - Fintype.card S := by
  have he : I.reticulation + Fintype.card S = ∑ s : S, I.multiplicity s := by
    calc
      I.reticulation + Fintype.card S = ∑ s : S, (I.multiplicity s - 1 + 1) := by
        simp [reticulation, Finset.sum_add_distrib]
      _ = ∑ s : S, I.multiplicity s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact Nat.sub_add_cancel (I.multiplicity_positive s)
  rw [I.occurrence_sum] at he
  omega

theorem hybrid_bound : Fintype.card I.Repeated ≤ Fintype.card S :=
  Fintype.card_le_of_injective (fun s : I.Repeated => s.val) Subtype.val_injective

end
end GhostTransferChallenge

-- Source: GhostTransfer/Degrees.lean

namespace GhostTransferChallenge
noncomputable section
open scoped Classical
open Finset
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

private theorem fibre_one {A B : Type} [Fintype A] (f : A → B) (a : A) (b : B)
    (h : ∀ x, f x = b ↔ x = a) : Fintype.card {x : A // f x = b} = 1 := by
  classical
  letI : Unique {x : A // f x = b} :=
    { default := ⟨a, (h a).mpr rfl⟩
      uniq := by
        intro x
        apply Subtype.ext
        exact (h x.val).mp x.property }
  exact Fintype.card_unique

private theorem fibre_zero {A B : Type} [Fintype A] (f : A → B) (b : B)
    (h : ∀ x, f x ≠ b) : Fintype.card {x : A // f x = b} = 0 := by
  classical
  letI : IsEmpty {x : A // f x = b} := ⟨fun x => h x.val x.property⟩
  exact Fintype.card_eq_zero

theorem indegree_plant : I.indegree .plant = 0 := by
  apply fibre_zero
  intro a
  cases a <;> simp [head]

theorem outdegree_plant : I.outdegree .plant = 1 := by
  apply fibre_one I.tail .stem
  intro a
  cases a <;> simp [tail]

theorem indegree_crown : I.indegree .crown = 1 := by
  apply fibre_one I.head .stem
  intro a
  cases a <;> simp [head]

theorem indegree_inner (v : I.Inner) : I.indegree (.inner v) = 1 := by
  apply fibre_one I.head (.original v.val)
  intro a
  cases a <;> simp [head]

theorem outdegree_tip (s : S) : I.outdegree (.tip s) = 0 := by
  apply fibre_zero
  intro a
  cases a <;> simp [tail]

theorem outdegree_joint (s : I.Repeated) : I.outdegree (.joint s) = 1 := by
  apply fibre_one I.tail (.terminal s)
  intro a
  cases a <;> simp [tail]

def incomingTargetEquiv (s : S) : I.Copies s ≃ {a : Arc I // I.head a = I.leafTarget s} :=
  Equiv.ofBijective
    (fun o => ⟨I.occurrenceArc o.val, by rw [I.occurrence_head, o.property]⟩)
    (by
      constructor
      · intro o p h
        apply Subtype.ext
        exact I.occurrenceArc_injective (congrArg Subtype.val h)
      · rintro ⟨a, ha⟩
        cases a with
        | stem => exact False.elim (I.leafTarget_ne_crown s ha.symm)
        | original v =>
          by_cases hv : I.event v = .leaf
          · have hl : I.species v = s := I.leafTarget_injective (by simpa [head, target, hv] using ha)
            exact ⟨⟨.inl ⟨v, hv⟩, hl⟩, rfl⟩
          · have hh : I.leafTarget s = .inner ⟨v, hv⟩ := by simpa [head, target, hv] using ha.symm
            exact False.elim (I.leafTarget_ne_inner s ⟨v, hv⟩ hh)
        | ghost t =>
          have hl : I.species (I.ghostLeaf t) = s := I.leafTarget_injective ha
          exact ⟨⟨.inr t, hl⟩, rfl⟩
        | terminal t =>
          unfold head leafTarget at ha
          split at ha
          · contradiction
          · rename_i hs
            have ht : t.val = s := Node.tip.inj ha
            exact False.elim (hs (ht ▸ t.property)))

theorem indegree_target (s : S) : I.indegree (I.leafTarget s) = I.multiplicity s := by
  rw [indegree, ← Fintype.card_congr (I.incomingTargetEquiv s), I.copies_card]

theorem indegree_joint (s : I.Repeated) : I.indegree (.joint s) = I.multiplicity s.val := by
  simpa [leafTarget, s.property] using I.indegree_target s.val

theorem indegree_tip_repeated (s : I.Repeated) : I.indegree (.tip s.val) = 1 := by
  apply fibre_one I.head (.terminal s)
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
      have hl : I.species (I.ghostLeaf t) = s.val := Node.tip.inj he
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

theorem indegree_tip (s : S) : I.indegree (.tip s) = 1 := by
  by_cases h : 2 ≤ I.multiplicity s
  · exact I.indegree_tip_repeated ⟨s, h⟩
  · have hh := I.indegree_target s
    simpa [leafTarget, h, I.single_multiplicity s h] using hh

/-- The sum of the actual indegree excesses of all hybrid vertices. The degree
    theorems show that precisely these `joint` vertices have indegree at least two. -/
def graphReticulation : ℕ := ∑ s : I.Repeated, (I.indegree (.joint s) - 1)

theorem graph_reticulation_eq : I.graphReticulation = I.reticulation := by
  have hsplit := Fintype.sum_subtype_add_sum_subtype
    (fun s : S => 2 ≤ I.multiplicity s) (fun s => I.multiplicity s - 1)
  have hz : (∑ s : {s : S // ¬ 2 ≤ I.multiplicity s}, (I.multiplicity s.val - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [I.single_multiplicity s.val s.property]
  rw [hz, add_zero] at hsplit
  simpa [graphReticulation, reticulation, I.indegree_joint] using hsplit

theorem graph_reticulation_exact : I.graphReticulation =
    Fintype.card I.Leaf + Fintype.card I.Transfer - Fintype.card S := by
  rw [I.graph_reticulation_eq, I.reticulation_exact]

def childArc {u : V} (v : I.Child u) : Arc I :=
  if h : I.crossed v.val = true then .ghost ⟨v.val, h⟩ else .original v.val

theorem childArc_tail {u : I.Inner} (v : I.Child u.val) : I.tail (I.childArc v) = .inner u := by
  unfold childArc
  split
  · simp [tail, v.property.2]
  · rename_i hc
    have hcf : I.crossed v.val = false := by cases hh : I.crossed v.val <;> simp_all
    exact (I.attachment_inner v.val u).mpr ⟨v.property.1, hcf, v.property.2⟩

def outgoingInnerEquiv (u : I.Inner) : I.Child u.val ≃ {a : Arc I // I.tail a = .inner u} :=
  Equiv.ofBijective
    (fun v => ⟨I.childArc v, I.childArc_tail v⟩)
    (by
      constructor
      · intro v w h
        have he := congrArg Subtype.val h
        apply Subtype.ext
        unfold childArc at he
        split at he <;> split at he <;> simp_all
      · rintro ⟨a, ha⟩
        cases a with
        | stem => simp [tail] at ha
        | terminal s => simp [tail] at ha
        | original v =>
          obtain ⟨hr, hc, hp⟩ := (I.attachment_inner v u).mp ha
          exact ⟨⟨v, hr, hp⟩, by simp [childArc, hc]⟩
        | ghost t =>
          have hp : I.parent t.val = u.val := by
            have hsub := Node.inner.inj ha
            exact congrArg Subtype.val hsub
          exact ⟨⟨t.val, I.transferred_ne_root t.property, hp⟩, by simp [childArc, t.property]⟩)

theorem outdegree_inner (u : I.Inner) :
    I.outdegree (.inner u) = ((univ : Finset V).filter fun v => v ≠ I.root ∧ I.parent v = u.val).card := by
  rw [outdegree, ← Fintype.card_congr (I.outgoingInnerEquiv u)]
  simp [Child, Fintype.card_subtype]

theorem inner_branches (u : I.Inner) : 2 ≤ I.outdegree (.inner u) := by
  rw [I.outdegree_inner]
  exact I.branching u.val u.property

theorem crown_branches (H : I.Observed) : 2 ≤ I.outdegree .crown := by
  obtain ⟨v, hv⟩ := H.nonzero
  let f : Bool → {a : Arc I // I.tail a = .crown} := fun b =>
    if b then ⟨.original v, (I.attachment_crown v).mpr (Or.inr hv)⟩
    else ⟨.original I.root, (I.attachment_crown I.root).mpr (Or.inl rfl)⟩
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> try rfl
    all_goals
      have he := congrArg Subtype.val h
      simp [f] at he
      exact False.elim (I.transferred_ne_root hv (by simpa [eq_comm] using he))
  have hc := Fintype.card_le_of_injective f hf
  simpa [outdegree] using hc

theorem nonroot_positive (v : Node I) (h : v ≠ .plant) : 0 < I.indegree v := by
  cases v with
  | plant => exact False.elim (h rfl)
  | crown => simp [I.indegree_crown]
  | inner u => simp [I.indegree_inner]
  | joint s => rw [I.indegree_joint]; exact I.multiplicity_positive s.val
  | tip s => simp [I.indegree_tip]

theorem plant_reaches (v : Node I) : I.Reach .plant v := by
  have aux : ∀ n, ∀ v : Node I, I.rank v = n → I.Reach .plant v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases hp : v = .plant
      · subst v
        exact Relation.ReflTransGen.refl
      · have hc := I.nonroot_positive v hp
        obtain ⟨a⟩ := (Fintype.card_pos_iff.mp hc)
        have hr : I.rank (I.tail a.val) < n := by
          have hh := I.arc_rank a.val
          rw [a.property, hv] at hh
          exact hh
        have ht := ih (I.rank (I.tail a.val)) hr (I.tail a.val) rfl
        exact ht.tail ⟨a.val, rfl, a.property⟩
  exact aux (I.rank v) v rfl

structure NetworkValid : Prop where
  species_count : 2 ≤ Fintype.card S
  acyclic : ∀ v, ¬ Relation.TransGen I.Edge v v
  reachable : ∀ v, I.Reach .plant v
  planted_in : I.indegree .plant = 0
  planted_out : I.outdegree .plant = 1
  crown_in : I.indegree .crown = 1
  crown_out : 2 ≤ I.outdegree .crown
  inner_in : ∀ v : I.Inner, I.indegree (.inner v) = 1
  inner_out : ∀ v : I.Inner, 2 ≤ I.outdegree (.inner v)
  joint_in : ∀ s : I.Repeated, 2 ≤ I.indegree (.joint s)
  joint_out : ∀ s : I.Repeated, I.outdegree (.joint s) = 1
  tip_in : ∀ s, I.indegree (.tip s) = 1
  tip_out : ∀ s, I.outdegree (.tip s) = 0

theorem network_valid (H : I.Observed) : I.NetworkValid :=
  { species_count := I.observed_species_count H
    acyclic := I.no_cycle
    reachable := I.plant_reaches
    planted_in := I.indegree_plant
    planted_out := I.outdegree_plant
    crown_in := I.indegree_crown
    crown_out := I.crown_branches H
    inner_in := I.indegree_inner
    inner_out := I.inner_branches
    joint_in := fun s => by rw [I.indegree_joint]; exact s.property
    joint_out := I.outdegree_joint
    tip_in := I.indegree_tip
    tip_out := I.outdegree_tip }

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
end GhostTransferChallenge

-- Source: GhostTransfer/Timing.lean

namespace GhostTransferChallenge
noncomputable section
open scoped Classical
variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
variable (I : Input V S)

def geneTime (v : V) : ℚ :=
  if I.event v = .leaf then 2 * (I.maxDepth : ℚ) + 5 else 2 * (I.depth v : ℚ) + 2

def nodeTime : Node I → ℚ
  | .plant => -1
  | .crown => 0
  | .inner v => 2 * (I.depth v.val : ℚ) + 2 +
      if I.event v.val = .speciation then 0 else 1/2
  | .joint _ => 2 * (I.maxDepth : ℚ) + 4
  | .tip _ => 2 * (I.maxDepth : ℚ) + 5

def Inside (a : Arc I) (t : ℚ) : Prop := I.nodeTime (I.tail a) < t ∧ t < I.nodeTime (I.head a)

theorem inner_time_bounds (v : I.Inner) :
    2 * (I.depth v.val : ℚ) + 2 ≤ I.nodeTime (.inner v) ∧
    I.nodeTime (.inner v) ≤ 2 * (I.depth v.val : ℚ) + 5/2 := by
  unfold nodeTime
  split <;> constructor <;> linarith

theorem target_time_bound (s : S) :
    2 * (I.maxDepth : ℚ) + 4 ≤ I.nodeTime (I.leafTarget s) := by
  unfold leafTarget
  split <;> simp only [nodeTime] <;> linarith

theorem attachment_time_lt {v : V} (hv : I.event v ≠ .leaf) :
    I.nodeTime (I.attachment v) < 2 * (I.depth v : ℚ) + 2 := by
  unfold attachment
  split
  · simp only [nodeTime]
    have hn : (0 : ℚ) ≤ I.depth v := by positivity
    linarith
  · rename_i h
    have hr : v ≠ I.root := fun hh => h (Or.inl hh)
    have hd : (I.depth (I.parent v) : ℚ) + 1 ≤ I.depth v := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
    have hb := (I.inner_time_bounds ⟨I.parent v, I.parent_internal hr⟩).2
    linarith

theorem arc_dated (a : Arc I) : I.nodeTime (I.tail a) < I.nodeTime (I.head a) := by
  cases a with
  | stem => norm_num [tail, head, nodeTime]
  | terminal s => simp only [tail, head, nodeTime]; linarith
  | ghost t =>
    have hp := (I.inner_time_bounds
      ⟨I.parent t.val, I.parent_internal (I.transferred_ne_root t.property)⟩).2
    have hm : (I.depth (I.parent t.val) : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max _
    have ht := I.target_time_bound (I.species (I.ghostLeaf t))
    change I.nodeTime (.inner _) < I.nodeTime (I.leafTarget _)
    linarith
  | original v =>
    by_cases hv : I.event v = .leaf
    · have ht := I.target_time_bound (I.species v)
      simp only [tail, head, target, dif_pos hv]
      unfold attachment
      split
      · simp only [nodeTime]
        have hm : (0 : ℚ) ≤ I.maxDepth := by positivity
        linarith
      · rename_i h
        have hr : v ≠ I.root := fun hh => h (Or.inl hh)
        have hp := (I.inner_time_bounds ⟨I.parent v, I.parent_internal hr⟩).2
        have hm : (I.depth (I.parent v) : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max _
        linarith
    · have h1 := I.attachment_time_lt hv
      have h2 := (I.inner_time_bounds ⟨v, hv⟩).1
      simpa only [tail, head, target, dif_neg hv] using lt_of_lt_of_le h1 h2

theorem gene_edge_dated {u v : V} (hr : v ≠ I.root) (hp : I.parent v = u) :
    I.geneTime u < I.geneTime v := by
  have hui : I.event u ≠ .leaf := by rw [← hp]; exact I.parent_internal hr
  have hd : (I.depth u : ℚ) + 1 ≤ I.depth v := by
    rw [← hp]
    exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v hr))
  have hm : (I.depth u : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max u
  unfold geneTime
  rw [if_neg hui]
  split <;> linarith

theorem event_inside {v : V} (hv : I.event v ≠ .leaf)
    (hs : I.event v ≠ .speciation) : I.Inside (.original v) (I.geneTime v) := by
  have hl := I.attachment_time_lt hv
  constructor
  · simpa [tail, geneTime, hv] using hl
  · norm_num [head, target, hv, nodeTime, hs, geneTime]

theorem speciation_time {v : V} (hv : I.event v = .speciation) :
    I.geneTime v = I.nodeTime (I.phead (I.place v)) := by
  simp [geneTime, place, hv, phead, nodeTime]

theorem leaf_time (v : I.Leaf) :
    I.geneTime v.val = I.nodeTime (.tip (I.species v.val)) := by
  simp [geneTime, v.property, nodeTime]

theorem transfer_landing_overlap (v : I.Transfer) :
    I.Inside (.original (I.parent v.val)) (I.geneTime (I.parent v.val)) ∧
    I.Inside (.original v.val) (I.geneTime (I.parent v.val)) := by
  have hr := I.transferred_ne_root v.property
  have hu := I.transfer_source v.val v.property
  have hui : I.event (I.parent v.val) ≠ .leaf := by simp [hu]
  have hus : I.event (I.parent v.val) ≠ .speciation := by simp [hu]
  refine ⟨I.event_inside hui hus, ?_, ?_⟩
  · have hc : I.attachment v.val = .crown := (I.attachment_crown v.val).mpr (Or.inr v.property)
    simp only [tail, hc, nodeTime, geneTime, if_neg hui]
    have hn : (0 : ℚ) ≤ I.depth (I.parent v.val) := by positivity
    linarith
  · have hm : (I.depth (I.parent v.val) : ℚ) ≤ I.maxDepth := by exact_mod_cast I.depth_le_max _
    have hd : (I.depth (I.parent v.val) : ℚ) + 1 ≤ I.depth v.val := by
      exact_mod_cast (Nat.succ_le_of_lt (I.parent_depth v.val hr))
    by_cases hv : I.event v.val = .leaf
    · have ht := I.target_time_bound (I.species v.val)
      simp only [geneTime, if_neg hui, head, target, dif_pos hv]
      linarith
    · have ht := (I.inner_time_bounds ⟨v.val, hv⟩).1
      simp only [geneTime, if_neg hui, head, target, dif_neg hv]
      linarith

structure ReconciliationValid : Prop where
  leaves : ∀ v : I.Leaf, I.place v.val = .inl (.tip (I.species v.val))
  speciations : ∀ u, I.event u = .speciation →
    ∃ v w, I.VEdge u v ∧ I.VEdge u w ∧
      I.Fork (I.phead (I.place u)) (I.phead (I.place v)) (I.phead (I.place w))
  arcs : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → I.place v = .inr (.original v)
  ancestry : ∀ u v, Relation.TransGen I.VEdge u v →
    I.PReach (I.place u) (I.place v) ∧ I.place u ≠ I.place v
  transfers : ∀ v : I.Transfer,
    ¬ I.PReach (I.place (I.parent v.val)) (I.place v.val) ∧
    ¬ I.PReach (I.place v.val) (I.place (I.parent v.val))
  species_dates : ∀ a, I.nodeTime (I.tail a) < I.nodeTime (I.head a)
  gene_dates : ∀ u v, v ≠ I.root → I.parent v = u → I.geneTime u < I.geneTime v
  spec_dates : ∀ v, I.event v = .speciation → I.geneTime v = I.nodeTime (I.phead (I.place v))
  leaf_dates : ∀ v : I.Leaf, I.geneTime v.val = I.nodeTime (.tip (I.species v.val))
  arc_dates : ∀ v, I.event v ≠ .leaf → I.event v ≠ .speciation → I.Inside (.original v) (I.geneTime v)
  landing_dates : ∀ v : I.Transfer,
    I.Inside (.original (I.parent v.val)) (I.geneTime (I.parent v.val)) ∧
    I.Inside (.original v.val) (I.geneTime (I.parent v.val))

theorem reconciliation_valid (H : I.Observed) : I.ReconciliationValid :=
  { leaves := I.place_leaf
    speciations := fun _ h => I.speciation_reconciliation H h
    arcs := fun v hv hs => by simp [place, hv, hs]
    ancestry := fun _ _ h => I.vertical_ancestry h
    transfers := I.transfer_incomparable H
    species_dates := I.arc_dated
    gene_dates := fun _ _ h p => I.gene_edge_dated h p
    spec_dates := fun _ h => I.speciation_time h
    leaf_dates := I.leaf_time
    arc_dates := fun _ h s => I.event_inside h s
    landing_dates := I.transfer_landing_overlap }

theorem universal_extension (H : I.Observed) :
    I.NetworkValid ∧ I.ReconciliationValid ∧
    Fintype.card I.Repeated ≤ Fintype.card S ∧
    I.graphReticulation = Fintype.card I.Leaf + Fintype.card I.Transfer - Fintype.card S :=
  ⟨I.network_valid H, I.reconciliation_valid H, I.hybrid_bound, I.graph_reticulation_exact⟩

end
end GhostTransferChallenge
