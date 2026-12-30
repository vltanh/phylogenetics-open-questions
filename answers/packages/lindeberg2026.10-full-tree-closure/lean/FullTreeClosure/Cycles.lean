module

public import FullTreeClosure.Retain

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

open Cherry
open scoped Classical
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Hierarchy X} {x y : X} {p q : Label X} {s t : Finset X}

variable [Fact (Fintype.card X ≠ 2)]

variable {c e : Cherry H}


def rotate (H : Hierarchy X) (s : Finset X) : Equiv.Perm (Label X) :=
  Classical.choose (retained H s).exists_cycleOn

lemma rotates (H : Hierarchy X) (s : Finset X) :
    (rotate H s).IsCycleOn (retained H s) :=
  (Classical.choose_spec (retained H s).exists_cycleOn).1

def source (H : Hierarchy X) (q : Label X) : Label X :=
  if f : Dropped H q then (Classical.choose f).val
  else if k : Small H (lca H q) then (Classical.choose k).val
  else rotate H (lca H q) q

def treeArcs (H : Hierarchy X) : Finset (Comparison X) :=
  (wide H).image fun q => (source H q,q)

lemma tree_card (H : Hierarchy X) : (treeArcs H).card = Budget H := by
  rw [budget_card (Fact.out : Fintype.card X ≠ 2)]
  exact card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)

lemma raw_tree : Raw (treeArcs H) p q ↔ q ∈ wide H ∧ p = source H q := by
  constructor
  · intro k
    obtain ⟨t,h,j⟩ := mem_image.mp k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    exact ⟨h,rfl⟩
  rintro ⟨h,rfl⟩
  exact mem_image_of_mem _ h

lemma cherry_source (c : Cherry H) : source H (omitted c) = c.val := by
  have k : Dropped H (omitted c) := ⟨c,rfl⟩
  rw [source,dite_eq_left k]
  exact congrArg Subtype.val (omitted_inj (Classical.choose_spec k))

lemma raw_omitted (c : Cherry H) : Raw (treeArcs H) c.val (omitted c) :=
  raw_tree.mpr ⟨(omission c).1,(cherry_source c).symm⟩

lemma direct (k : Dropped H q ∨ Small H (lca H q)) :
    ∃ c : Cherry H, source H q = c.val ∧ lca H q = parent c := by
  by_cases f : Dropped H q
  · obtain ⟨c,rfl⟩ := f
    exact ⟨c,cherry_source c,(omission c).2⟩
  have t := k.resolve_left f
  rw [source,dite_eq_right f,dite_eq_left t]
  exact ⟨_,rfl,(Classical.choose_spec t).1⟩

lemma cycle_source (h : q ∈ retained H s) (k : ¬ Small H s) :
    source H q = rotate H s q ∧ source H q ∈ retained H s := by
  obtain ⟨_,e,j⟩ := retained_mem.mp h
  rw [source,dite_eq_right j,e,dite_eq_right k]
  exact ⟨rfl,(rotates H s).1.mapsTo h⟩

lemma cycle_path (hp : p ∈ retained H s) (hq : q ∈ retained H s) (k : ¬ Small H s) :
    ReflTransGen (Raw (treeArcs H)) p q := by
  obtain ⟨n,-,hn⟩ := (rotates H s).exists_pow_eq hq hp
  rw [←hn]
  clear hn
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have j : (rotate H s ^ n) q ∈ retained H s := (rotates H s).1.mapsTo.perm_pow n hq
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact .head (raw_tree.mpr ⟨(retained_mem.mp j).1,(cycle_source j k).1.symm⟩) ih

lemma raw_source (h : q ∈ wide H) : (source H q).val ⊆ lca H q ∧
    (q.val ⊆ lca H (source H q) → ReflTransGen (Raw (treeArcs H)) q (source H q)) := by
  by_cases d : Dropped H q ∨ Small H (lca H q)
  · obtain ⟨c,e,g⟩ := direct d
    rw [e]
    refine ⟨g.symm ▸ (sub c).1,?_⟩
    intro t
    exact ((sub c).2 (g ▸ (law H q).2.2 _ c.property.2
      (t.trans ((law H _).2.2 _ c.property.2 Subset.rfl)))).elim
  obtain ⟨f,k⟩ := not_or.mp d
  have j := retained_mem.mpr ⟨h,rfl,f⟩
  have a := (cycle_source j k).2
  exact ⟨(law H _).2.1.trans (retained_mem.mp a).2.1.subset,fun _ => cycle_path j a k⟩

lemma tree_restricted (H : Hierarchy X) : Restricted (family H).profile.rel (treeArcs H) := by
  intro p q e
  obtain ⟨h,rfl⟩ := raw_tree.mp e
  exact ⟨trivial,trivial,(raw_source h).1⟩

lemma tree_faithful (H : Hierarchy X) : Faithful (family H).profile.rel (treeArcs H) := by
  intro p q e
  refine ⟨tree_restricted H _ _ e,fun path => plus_rel (tree_restricted H)
    (path_plus (raw_support e).2 path),?_⟩
  obtain ⟨h,rfl⟩ := raw_tree.mp e
  exact fun r => (raw_source h).2 r.2.2

lemma tree_support (H : Hierarchy X) (q : Label X) : Supported (treeArcs H) q := by
  rcases size_label q with f|f
  · exact .inl f
  by_cases k : q.val ∈ H.clusters
  · exact (raw_support (raw_omitted (⟨q,f,k⟩ : Cherry H))).1
  exact (raw_support (raw_tree.mpr ⟨wide_of_nonmember k,rfl⟩)).2

end

end FullTreeClosureDraft.Proof
