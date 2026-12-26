import GhostTransfer.Input

namespace GhostTransfer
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
end GhostTransfer
