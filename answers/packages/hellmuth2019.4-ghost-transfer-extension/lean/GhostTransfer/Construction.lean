import GhostTransfer.Input

namespace GhostTransfer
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
end GhostTransfer
