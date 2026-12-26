import Mathlib

/-! Finite event-labelled trees, with their literal parent map. -/
namespace GhostTransfer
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
end GhostTransfer
