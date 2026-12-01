module

public import BinetCounts.Defs

@[expose] public section

namespace BinetCounts

variable {α : Type}

/-- All actual vertex/stem positions of a binary tree. `false` selects the left child. -/
def BTree.slots : BTree α → List (List Bool)
  | .leaf _ => [[]]
  | .fork l r => [] :: (l.slots.map (false :: ·) ++ r.slots.map (true :: ·))

/-- Graft a new leaf at an actual tree position, placing the old subtree on the left.
An invalid address is ignored; all bridge theorems below require membership in `slots`. -/
def BTree.insertAt (x : α) : BTree α → List Bool → BTree α
  | t, [] => .fork t (.leaf x)
  | .leaf a, _ :: _ => .leaf a
  | .fork l r, false :: p => .fork (l.insertAt x p) r
  | .fork l r, true :: p => .fork l (r.insertAt x p)

/-- Delete every occurrence of a label and suppress unary vertices. Under the
distinct-leaf hypotheses this deletes exactly one leaf and its parent. -/
def BTree.eraseLabel [DecidableEq α] (x : α) : BTree α → Option (BTree α)
  | .leaf a => if a = x then none else some (.leaf a)
  | .fork l r =>
      match l.eraseLabel x, r.eraseLabel x with
      | none, none => none
      | none, some r' => some r'
      | some l', none => some l'
      | some l', some r' => some (.fork l' r')

/-- The actual addresses of occurrences of a leaf label. -/
def BTree.locations [DecidableEq α] (x : α) : BTree α → List (List Bool)
  | .leaf a => if a = x then [[]] else []
  | .fork l r => (l.locations x).map (false :: ·) ++
      (r.locations x).map (true :: ·)

@[simp] theorem nil_mem_slots (t : BTree α) : [] ∈ t.slots := by
  cases t <;> simp [BTree.slots]

@[simp] theorem left_mem_slots (l r : BTree α) (p : List Bool) :
    (false :: p) ∈ (BTree.fork l r).slots ↔ p ∈ l.slots := by
  simp [BTree.slots, List.mem_map]

@[simp] theorem right_mem_slots (l r : BTree α) (p : List Bool) :
    (true :: p) ∈ (BTree.fork l r).slots ↔ p ∈ r.slots := by
  simp [BTree.slots, List.mem_map]

/-- A binary tree with k leaves has exactly 2k-1 actual edge/stem slots. -/
theorem slots_length (t : BTree α) : t.slots.length + 1 = 2 * t.frontier.length := by
  induction t with
  | leaf a => simp [BTree.slots, BTree.frontier]
  | fork l r ihL ihR =>
    simp only [BTree.slots, BTree.frontier, List.length_cons, List.length_append,
      List.length_map]
    omega

theorem slots_nodup (t : BTree α) : t.slots.Nodup := by
  induction t with
  | leaf a => simp [BTree.slots]
  | fork l r ihL ihR =>
    rw [BTree.slots, List.nodup_cons]
    constructor
    · simp [List.mem_append, List.mem_map]
    · apply List.nodup_append'.mpr
      refine ⟨ihL.map (by intro a b h; exact List.cons.inj h |>.2),
        ihR.map (by intro a b h; exact List.cons.inj h |>.2), ?_⟩
      apply List.disjoint_left.mpr
      intro p hpL hpR
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hpL
      obtain ⟨v, _, hv⟩ := List.mem_map.mp hpR
      have : (false :: u) = (true :: v) := hu.trans hv.symm
      simp at this

theorem eraseLabel_of_fresh [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) : t.eraseLabel x = some t := by
  induction t with
  | leaf a =>
    have hax : a ≠ x := by simpa [BTree.frontier, eq_comm] using hx
    simp [BTree.eraseLabel, hax]
  | fork l r ihL ihR =>
    have hl : x ∉ l.frontier := fun h => hx (by simp [BTree.frontier, h])
    have hr : x ∉ r.frontier := fun h => hx (by simp [BTree.frontier, h])
    simp [BTree.eraseLabel, ihL hl, ihR hr]

/-- Actual deletion is a left inverse of every valid fresh-leaf graft. -/
theorem eraseLabel_insertAt [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).eraseLabel x = some t := by
  induction t generalizing p with
  | leaf a =>
    have hp0 : p = [] := by simpa [BTree.slots] using hp
    subst p
    have hax : a ≠ x := by simpa [BTree.frontier, eq_comm] using hx
    simp [BTree.insertAt, BTree.eraseLabel, hax]
  | fork l r ihL ihR =>
    have hl : x ∉ l.frontier := fun h => hx (by simp [BTree.frontier, h])
    have hr : x ∉ r.frontier := fun h => hx (by simp [BTree.frontier, h])
    cases p with
    | nil =>
      simp [BTree.insertAt, BTree.eraseLabel,
        eraseLabel_of_fresh x l hl, eraseLabel_of_fresh x r hr]
    | cons b p =>
      cases b with
      | false =>
        have hpL := (left_mem_slots l r p).mp hp
        simp [BTree.insertAt, BTree.eraseLabel, ihL hl p hpL, eraseLabel_of_fresh x r hr]
      | true =>
        have hpR := (right_mem_slots l r p).mp hp
        simp [BTree.insertAt, BTree.eraseLabel, eraseLabel_of_fresh x l hl, ihR hr p hpR]

theorem locations_of_fresh [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) : t.locations x = [] := by
  induction t with
  | leaf a =>
    have hax : a ≠ x := by simpa [BTree.frontier, eq_comm] using hx
    simp [BTree.locations, hax]
  | fork l r ihL ihR =>
    have hl : x ∉ l.frontier := fun h => hx (by simp [BTree.frontier, h])
    have hr : x ∉ r.frontier := fun h => hx (by simp [BTree.frontier, h])
    simp [BTree.locations, ihL hl, ihR hr]

/-- The graft position is recoverable from the new leaf's unique actual address. -/
theorem locations_insertAt [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).locations x = [p ++ [true]] := by
  induction t generalizing p with
  | leaf a =>
    have hp0 : p = [] := by simpa [BTree.slots] using hp
    subst p
    have hax : a ≠ x := by simpa [BTree.frontier, eq_comm] using hx
    simp [BTree.insertAt, BTree.locations, hax]
  | fork l r ihL ihR =>
    have hl : x ∉ l.frontier := fun h => hx (by simp [BTree.frontier, h])
    have hr : x ∉ r.frontier := fun h => hx (by simp [BTree.frontier, h])
    cases p with
    | nil =>
      simp [BTree.insertAt, BTree.locations,
        locations_of_fresh x l hl, locations_of_fresh x r hr]
    | cons b p =>
      cases b with
      | false =>
        have hpL := (left_mem_slots l r p).mp hp
        simp [BTree.insertAt, BTree.locations, ihL hl p hpL, locations_of_fresh x r hr]
      | true =>
        have hpR := (right_mem_slots l r p).mp hp
        simp [BTree.insertAt, BTree.locations, locations_of_fresh x l hl, ihR hr p hpR]

/-- Grafting is injective jointly in the original actual tree and its actual slot. -/
theorem insertAt_injective [DecidableEq α] (x : α) (s t : BTree α)
    (hs : x ∉ s.frontier) (ht : x ∉ t.frontier)
    (p q : List Bool) (hp : p ∈ s.slots) (hq : q ∈ t.slots)
    (h : s.insertAt x p = t.insertAt x q) : s = t ∧ p = q := by
  have hd := congrArg (BTree.eraseLabel x) h
  rw [eraseLabel_insertAt x s hs p hp, eraseLabel_insertAt x t ht q hq] at hd
  have hst : s = t := Option.some.inj hd
  have hl := congrArg (BTree.locations x) h
  rw [locations_insertAt x s hs p hp, locations_insertAt x t ht q hq] at hl
  have hpq : p ++ [true] = q ++ [true] := (List.cons.inj hl).1
  exact ⟨hst, List.append_cancel_right hpq⟩

theorem frontier_nonempty (t : BTree α) : ∃ a, a ∈ t.frontier := by
  induction t with
  | leaf a => exact ⟨a, by simp [BTree.frontier]⟩
  | fork l r ihL _ =>
    obtain ⟨a, ha⟩ := ihL
    exact ⟨a, by simp [BTree.frontier, ha]⟩

theorem frontier_length_positive (t : BTree α) : 0 < t.frontier.length := by
  obtain ⟨a, ha⟩ := frontier_nonempty t
  exact List.length_pos_of_mem ha

theorem insertAt_frontier [DecidableEq α] (x : α) (t : BTree α)
    (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).frontier.toFinset = insert x t.frontier.toFinset := by
  induction t generalizing p with
  | leaf a =>
    have hp0 : p = [] := by simpa [BTree.slots] using hp
    subst p
    ext v
    simp [BTree.insertAt, BTree.frontier, or_comm]
  | fork l r ihL ihR =>
    cases p with
    | nil =>
      ext v
      simp [BTree.insertAt, BTree.frontier, or_comm, or_left_comm, or_assoc]
    | cons b p =>
      cases b with
      | false =>
        have h := ihL p ((left_mem_slots l r p).mp hp)
        simp only [BTree.insertAt, BTree.frontier, List.toFinset_append]
        rw [h]
        ext v
        simp [or_assoc]
      | true =>
        have h := ihR p ((right_mem_slots l r p).mp hp)
        simp only [BTree.insertAt, BTree.frontier, List.toFinset_append]
        rw [h]
        ext v
        simp [or_assoc, or_left_comm]

/-- Canonical left/right orientation of an actual labelled binary assembly tree. -/
def BTree.Ordered : BTree ℕ → Prop
  | .leaf _ => True
  | .fork l r => l.Ordered ∧ r.Ordered ∧
      MinBefore l.frontier.toFinset r.frontier.toFinset

/-- Fresh-largest-leaf grafts preserve the canonical unordered-tree representative. -/
theorem ordered_insertAt (x : ℕ) (t : BTree ℕ) (ht : t.Ordered)
    (hmax : ∀ a ∈ t.frontier, a < x) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).Ordered := by
  induction t generalizing p with
  | leaf a =>
    have hp0 : p = [] := by simpa [BTree.slots] using hp
    subst p
    have hax := hmax a (by simp [BTree.frontier])
    simp only [BTree.insertAt, BTree.Ordered]
    refine ⟨trivial, trivial, a, ?_, ?_⟩
    · simp [BTree.frontier]
    · intro b hb
      have hbx : b = x := by simpa [BTree.frontier] using hb
      simpa [hbx] using hax
  | fork l r ihL ihR =>
    have hlmax : ∀ a ∈ l.frontier, a < x := fun a ha => hmax a (by simp [BTree.frontier, ha])
    have hrmax : ∀ a ∈ r.frontier, a < x := fun a ha => hmax a (by simp [BTree.frontier, ha])
    cases p with
    | nil =>
      obtain ⟨a, ha⟩ := frontier_nonempty (.fork l r)
      refine ⟨ht, trivial, a, ?_, ?_⟩
      · simpa using ha
      · intro b hb
        have hbx : b = x := by simpa [BTree.frontier] using hb
        simpa [hbx] using hmax a ha
    | cons b p =>
      cases b with
      | false =>
        have hpL := (left_mem_slots l r p).mp hp
        refine ⟨ihL ht.1 hlmax p hpL, ht.2.1, ?_⟩
        obtain ⟨a, ha, hab⟩ := ht.2.2
        refine ⟨a, ?_, hab⟩
        rw [insertAt_frontier x l p hpL]
        exact Finset.mem_insert_of_mem ha
      | true =>
        have hpR := (right_mem_slots l r p).mp hp
        refine ⟨ht.1, ihR ht.2.1 hrmax p hpR, ?_⟩
        obtain ⟨a, ha, hab⟩ := ht.2.2
        refine ⟨a, ha, ?_⟩
        intro b hb
        rw [insertAt_frontier x r p hpR] at hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hlmax a (by simpa using ha)
        · exact hab b hb

/-- Exact total tree-edge/stem slots in an actual ordered forest. -/
theorem forest_tree_slots (xs : List (BTree α)) :
    (xs.map (fun t => t.slots.length)).sum + xs.length =
      2 * (xs.map (fun t => t.frontier.length)).sum := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    have ht := slots_length t
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Two ordered forests with k total leaves have 2k+2 insertion positions:
tree-edge/stem grafts plus the actual list gaps. This yields the factor 2k
when inserting leaf k into a forest pair on k-1 leaves. -/
theorem forest_pair_slots (xs ys : List (BTree α)) :
    (xs.map (fun t => t.slots.length)).sum +
      (ys.map (fun t => t.slots.length)).sum +
      (xs.length + 1) + (ys.length + 1) =
    2 * ((xs.map (fun t => t.frontier.length)).sum +
      (ys.map (fun t => t.frontier.length)).sum) + 2 := by
  have hx := forest_tree_slots xs
  have hy := forest_tree_slots ys
  omega

end BinetCounts
