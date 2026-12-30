module

public import LocusQuartets.RootCopies
public import LocusQuartets.RootForest

@[expose] public section

namespace LocusQuartets.Root

/-- An internal node is the common ancestor of a triple, minimal for that
triple, exactly when at least three marked leaves descend from it and both
child clades contain a mark. Every such node must be a speciation. -/
def tripleTags (p : Pattern) (u : Pick) : Tree → Bool
  | .leaf _ => true
  | .join l r =>
    (if 0 < hits u l.mask ∧ 0 < hits u r.mask ∧ 3 ≤ hits u (l.mask ||| r.mask)
     then spec p l.mask r.mask else true) &&
      tripleTags p u l && tripleTags p u r

/-- A path gives the address of an internal node. False selects the left
child and true selects the right child. -/
abbrev Address := List Bool

def descend (d : Bool) (v : Address × Split) : Address × Split := (d :: v.1, v.2)

/-- Find the deepest node with at least three marks. Its child with two
marks determines the resolved unrooted split. -/
def anchor (u : Pick) : Tree → Option (Address × Split)
  | .leaf _ => none
  | .join l r =>
    if 3 ≤ hits u l.mask then (anchor u l).map (descend false)
    else if 3 ≤ hits u r.mask then (anchor u r).map (descend true)
    else if hits u l.mask = 2 ∧ 0 < hits u r.mask then some ([], pairing (marked u) l.mask)
    else if hits u r.mask = 2 ∧ 0 < hits u l.mask then some ([], pairing (marked u) r.mask)
    else none

/-- One vote, with its equivalence class, from one choice of copies. -/
def ballot (p : Pattern) (u : Pick) (t : Tree) : Option (Address × Split) :=
  if tripleTags p u t then anchor u t else none

theorem tags_small (p : Pattern) (u : Pick) (t : Tree) (h : hits u t.mask ≤ 2) :
    tripleTags p u t = true := by
  induction t with
  | leaf => rfl
  | join l r hl hr =>
    have hp : ¬ (0 < hits u l.mask ∧ 0 < hits u r.mask ∧ 3 ≤ hits u (l.mask ||| r.mask)) :=
      fun h' => (not_le.mpr (Nat.lt_succ_of_le h)) h'.2.2
    rw [tripleTags, ite_eq_right hp, hl (le_trans (colors_left _ _ _) h),
      hr (le_trans (colors_right _ _ _) h)]
    rfl

variable {p : Pattern} {u : Pick} {t l r : Tree} {a : Address} {s : Split}

theorem anchor_large {m : ℕ} (ht : t.On m) (ha : anchor u t = some (a,s)) :
    3 ≤ hits u t.mask := by
  induction ht generalizing a with
  | leaf => simp [anchor] at ha
  | @join m i j l r _ hd _ hl hr _ _ =>
    rw [← hl.mask_eq, ← hr.mask_eq] at hd
    rw [Tree.mask, hits_add u hd]
    rw [anchor] at ha
    split at ha
    · omega
    split at ha
    · omega
    split at ha
    · omega
    split at ha
    · omega
    contradiction

private theorem ballot_iff :
    ballot p u t = some (a,s) ↔ tripleTags p u t = true ∧ anchor u t = some (a,s) := by
  simp [ballot]

private theorem split_eq (a b : Split) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem color_hits (u : Pick) (m : ℕ) : colors (marked u) m = hits u m := rfl

private theorem anchor_here (hd : Disjoint (lineages l.mask) (lineages r.mask)) :
    anchor u (.join l r) = some ([],s) ↔
    accepts (marked u) s l.mask r.mask (4 - hits u (l.mask ||| r.mask)) = true := by
  have ht := hits_bound u (l.mask ||| r.mask)
  rw [hits_add u hd] at ht
  rw [anchor, hits_add u hd]
  simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, split_eq, color_hits]
  split
  · simp only [Option.map_eq_some_iff, descend, Prod.mk.injEq, List.cons_ne_nil, false_and,
      and_false, exists_false, false_iff]
    omega
  split
  · simp only [Option.map_eq_some_iff, descend, Prod.mk.injEq, List.cons_ne_nil, false_and,
      and_false, exists_false, false_iff]
    omega
  split
  next h =>
    have hr : hits u r.mask = 1 ∨ hits u r.mask = 2 := by omega
    rcases hr with hr|hr <;> simp [h.1,hr]
  split
  next h =>
    have hl : hits u l.mask = 1 := by omega
    simp [hl, h.1]
  simp only [reduceCtorEq, false_iff]
  omega

theorem ballot_here (hd : Disjoint (lineages l.mask) (lineages r.mask)) :
    ballot p u (.join l r) = some ([],s) ↔
      spec p l.mask r.mask = true ∧
      accepts (marked u) s l.mask r.mask (4 - hits u (l.mask ||| r.mask)) = true := by
  rw [ballot_iff, anchor_here hd]
  apply and_congr_left
  intro h
  simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, split_eq, color_hits] at h
  have hl : hits u l.mask ≤ 2 := by omega
  have hr : hits u r.mask ≤ 2 := by omega
  have he : 0 < hits u l.mask ∧ 0 < hits u r.mask ∧ 3 ≤ hits u (l.mask ||| r.mask) := by
    rw [hits_add u hd]
    omega
  rw [tripleTags, ite_eq_left he, tags_small _ _ _ hl, tags_small _ _ _ hr,
    Bool.and_true, Bool.and_true]

private theorem anchor_left {i : ℕ} (hl : l.On i) :
    anchor u (.join l r) = some (false :: a,s) ↔ anchor u l = some (a,s) := by
  rw [anchor]
  split
  · simp [Option.map_eq_some_iff, descend]
  next hn =>
    have he : anchor u l ≠ some (a,s) := fun ha => hn (anchor_large hl ha)
    split
    · simp [Option.map_eq_some_iff, descend, he]
    split <;> simp [he]

private theorem anchor_right {j : ℕ} (hr : r.On j)
    (hd : Disjoint (lineages l.mask) (lineages r.mask)) :
    anchor u (.join l r) = some (true :: a,s) ↔ anchor u r = some (a,s) := by
  rw [anchor]
  split
  next hn =>
    have he : anchor u r ≠ some (a,s) := by
      intro ha
      have := anchor_large hr ha
      have hb := hits_bound u (l.mask ||| r.mask)
      rw [hits_add _ hd] at hb
      omega
    simp [Option.map_eq_some_iff, descend, he]
  split
  · simp [Option.map_eq_some_iff, descend]
  next hn =>
    have he : anchor u r ≠ some (a,s) := fun ha => hn (anchor_large hr ha)
    split <;> simp [he]

theorem ballot_left {i : ℕ} (hl : l.On i)
    (hd : Disjoint (lineages l.mask) (lineages r.mask)) :
    ballot p u (.join l r) = some (false :: a,s) ↔
      (spec p l.mask r.mask = true ∨ hits u r.mask = 0) ∧ ballot p u l = some (a,s) := by
  rw [ballot_iff, ballot_iff, anchor_left hl, ← and_assoc]
  apply and_congr_left
  intro ha
  have hle := anchor_large hl ha
  have hb := hits_bound u (l.mask ||| r.mask)
  rw [hits_add _ hd] at hb
  have hsmall := tags_small p u r (by omega)
  have he : (0 < hits u l.mask ∧ 0 < hits u r.mask ∧ 3 ≤ hits u (l.mask ||| r.mask)) ↔
      hits u r.mask ≠ 0 := by rw [hits_add _ hd]; omega
  simp only [tripleTags, he, hsmall, Bool.and_true, Bool.and_eq_true]
  by_cases hz : hits u r.mask = 0 <;> simp [hz]

theorem ballot_right {j : ℕ} (hr : r.On j)
    (hd : Disjoint (lineages l.mask) (lineages r.mask)) :
    ballot p u (.join l r) = some (true :: a,s) ↔
      (spec p l.mask r.mask = true ∨ hits u l.mask = 0) ∧ ballot p u r = some (a,s) := by
  rw [ballot_iff, ballot_iff, anchor_right hr hd, ← and_assoc]
  apply and_congr_left
  intro ha
  have hle := anchor_large hr ha
  have hb := hits_bound u (l.mask ||| r.mask)
  rw [hits_add _ hd] at hb
  have hsmall := tags_small p u l (by omega)
  have he : (0 < hits u l.mask ∧ 0 < hits u r.mask ∧ 3 ≤ hits u (l.mask ||| r.mask)) ↔
      hits u l.mask ≠ 0 := by rw [hits_add _ hd]; omega
  simp only [tripleTags, he, hsmall, Bool.and_true, Bool.and_eq_true]
  by_cases hz : hits u l.mask = 0 <;> simp [hz]

end LocusQuartets.Root
