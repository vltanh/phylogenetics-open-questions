module

public import MomentSweep.Defs
import all MomentSweep.Defs

public section
namespace MomentSweep

def orderedTree : Tree → Tree
  | .leaf a => .leaf a
  | .fork l r =>
    if l.least < r.least then .fork (orderedTree l) (orderedTree r)
    else .fork (orderedTree r) (orderedTree l)

theorem labels_nonempty (t : Tree) : 0 < t.labels.length := by
  induction t with
  | leaf a => simp [Tree.labels]
  | fork l r hl hr => simp only [Tree.labels, List.length_append]; omega

private theorem least_in_labels (t : Tree) : t.least ∈ t.labels := by
  induction t with
  | leaf a => simp [Tree.least, Tree.labels]
  | fork l r hl hr =>
    simp only [Tree.least, Tree.labels, List.mem_append]
    rw [min_def]
    split
    · exact Or.inl hl
    · exact Or.inr hr

theorem orderedTree_labels (t : Tree) : (orderedTree t).labels.Perm t.labels := by
  induction t with
  | leaf _ => rfl
  | fork l r hl hr =>
    unfold orderedTree
    split
    · exact hl.append hr
    · exact (hr.append hl).trans List.perm_append_comm

private theorem orderedTree_least (t : Tree) : (orderedTree t).least = t.least := by
  induction t with
  | leaf _ => rfl
  | fork l r hl hr =>
    unfold orderedTree
    split
    · simp only [Tree.least, hl, hr]
    · simp only [Tree.least, hl, hr, min_comm]

theorem orderedTree_score (t : Tree) : (orderedTree t).score = t.score := by
  induction t with
  | leaf _ => rfl
  | fork l r hl hr =>
    have hL := (orderedTree_labels l).length_eq
    have hR := (orderedTree_labels r).length_eq
    unfold orderedTree
    split
    · simp only [Tree.score, hl, hr, hL, hR]
    · simp only [Tree.score, hl, hr, hL, hR, Nat.dist_comm r.labels.length l.labels.length]
      ac_rfl

theorem orderedTree_valid (t : Tree) (ht : t.labels.Nodup) :
    (orderedTree t).orderedClades := by
  induction t with
  | leaf _ => trivial
  | fork l r ihl ihr =>
    obtain ⟨hl,hr,disjoint⟩ := List.nodup_append'.mp ht
    have ne : l.least ≠ r.least := by
      intro equal
      have member : l.least ∈ r.labels := equal ▸ least_in_labels r
      exact (List.disjoint_left.mp disjoint) (least_in_labels l) member
    unfold orderedTree
    split
    · rename_i h
      simp [Tree.orderedClades, ihl hl, ihr hr, orderedTree_least, h]
    · rename_i h
      have h' : r.least < l.least := by omega
      simp [Tree.orderedClades, ihl hl, ihr hr, orderedTree_least, h']

private abbrev Orientations (t : Tree) := {w : Tree // orderedTree w = t}

private theorem orientations_leaf (a : ℕ) : Nat.card (Orientations (.leaf a)) = 1 := by
  let f : Unit → Orientations (.leaf a) := fun _ => ⟨.leaf a,rfl⟩
  have surjective : Function.Surjective f := by
    rintro ⟨t,ht⟩
    cases t with
    | leaf x =>
      have hx : x = a := Tree.leaf.inj ht
      subst x
      exact ⟨(),rfl⟩
    | fork l r =>
      simp only [orderedTree] at ht
      split at ht <;> cases ht
  have equiv := Equiv.ofBijective f ⟨fun _ _ _ => Subsingleton.elim _ _, surjective⟩
  rw [← Nat.card_congr equiv]
  simp

private theorem least_of_orientation {l : Tree} (t : Orientations l) : t.val.least = l.least := by
  have h := orderedTree_least t.val
  rw [t.property] at h
  exact h.symm

private def forkOrient (l r : Tree) (h : l.least < r.least)
    (x : Bool × Orientations l × Orientations r) : Orientations (.fork l r) :=
  let ⟨b,u,v⟩ := x
  if b then ⟨.fork u.val v.val, by
    simp [orderedTree, u.property, v.property, least_of_orientation, h]⟩
  else ⟨.fork v.val u.val, by
    simp [orderedTree, u.property, v.property, least_of_orientation, Nat.not_lt_of_ge h.le]⟩

private theorem forkOrient_bijective (l r : Tree) (h : l.least < r.least) :
    Function.Bijective (forkOrient l r h) := by
  have hne : l ≠ r := fun e => (Nat.ne_of_lt h) (congrArg Tree.least e)
  constructor
  · rintro ⟨b,u,v⟩ ⟨c,u',v'⟩ eq
    cases b <;> cases c
    · have hp : Tree.fork v.val u.val = Tree.fork v'.val u'.val := congrArg Subtype.val eq
      obtain ⟨hv,hu⟩ := Tree.fork.inj hp
      cases Subtype.ext hv
      cases Subtype.ext hu
      rfl
    · have hp : Tree.fork v.val u.val = Tree.fork u'.val v'.val := congrArg Subtype.val eq
      have hn := congrArg orderedTree (Tree.fork.inj hp).1
      rw [v.property, u'.property] at hn
      exact (hne hn.symm).elim
    · have hp : Tree.fork u.val v.val = Tree.fork v'.val u'.val := congrArg Subtype.val eq
      have hn := congrArg orderedTree (Tree.fork.inj hp).1
      rw [u.property, v'.property] at hn
      exact (hne hn).elim
    · have hp : Tree.fork u.val v.val = Tree.fork u'.val v'.val := congrArg Subtype.val eq
      obtain ⟨hu,hv⟩ := Tree.fork.inj hp
      cases Subtype.ext hu
      cases Subtype.ext hv
      rfl
  · rintro ⟨w,hw⟩
    cases w with
    | leaf a => cases hw
    | fork u v =>
      simp only [orderedTree] at hw
      split at hw
      · obtain ⟨hu,hv⟩ := Tree.fork.inj hw
        exact ⟨⟨true,⟨u,hu⟩,⟨v,hv⟩⟩,rfl⟩
      · obtain ⟨hv,hu⟩ := Tree.fork.inj hw
        exact ⟨⟨false,⟨v,hv⟩,⟨u,hu⟩⟩,rfl⟩

theorem order_fiber_card (t : Tree) (ht : t.orderedClades) :
    Nat.card {w : Tree // orderedTree w = t} = 2^(t.labels.length-1) := by
  induction t with
  | leaf a =>
    rw [orientations_leaf]
    rfl
  | fork l r ihl ihr =>
    obtain ⟨hl,hr,h⟩ := ht
    let e := Equiv.ofBijective _ (forkOrient_bijective l r h)
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, ihl hl, ihr hr]
    have h₁ := labels_nonempty l
    have h₂ := labels_nonempty r
    simp only [Tree.labels, List.length_append]
    have hex : l.labels.length + r.labels.length - 1 =
        1 + ((l.labels.length - 1) + (r.labels.length - 1)) := by omega
    rw [hex, pow_add, pow_add]
    simp [Nat.card_eq_fintype_card]

end MomentSweep
