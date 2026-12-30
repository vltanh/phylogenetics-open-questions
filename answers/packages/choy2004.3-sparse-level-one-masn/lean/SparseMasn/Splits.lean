module

public import SparseMasn.Work

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}

namespace Network

variable {a b c h g x y s t : Fin v} {l m r q : List (Fin v)}


theorem arm_after_head (p : Follows N.Edge s (l ++ [h])) (k : x ∈ l) :
    N.Below (l.headD h) x := by
  cases l with
  | nil => contradiction
  | cons c l =>
    rcases List.mem_cons.mp k with rfl|i
    · exact .refl _
    · exact .inr (Follows.split (l := l) p.2 i).1

variable (d : N.Valid) (lev : N.BlockLevelOne)

include d lev

theorem Gall.own_arm (p : N.Gall s h l m) (k : x ∈ l) :
    ¬N.Below x (m.reverse.headD s) := by
  intro t
  obtain ⟨e,_,r⟩ := last_edge p.right
  have v := (arm_after_head p.left k).trans t
  obtain ⟨a,_,_⟩ := first_edge p.left
  rcases r with c|c
  · exact no_back d e (p.common d lev a (first_edge p.right).1 (p.head_ne d) v
      (arm_after_head p.right c))
  · exact no_back d a (c ▸ v)

theorem Gall.dominates (p : N.Gall s h l m) (k : ∀ a, N.Edge a h → N.Below x a) :
    N.Below x s := by
  have w := k _ (last_edge p.left).1
  have r := k _ (last_edge p.right).1
  rcases p.route d lev (w.trans (.edge (last_edge p.left).1)) with eq|(eq|a|a)|b
  · exact (no_back d (last_edge p.left).1 (eq ▸ w)).elim
  · exact .inl eq
  · exact (p.own_arm d lev a r).elim
  · exact (p.swap.own_arm d lev a w).elim
  · exact b

theorem Gall.same_split (p : N.Gall s h l m) (t' : N.Gall t h r q) : s = t :=
  anti d (t'.dominates d lev (fun _ e => (p.through (p.parent_on d e)).1))
    (p.dominates d lev (fun _ e => (t'.through (t'.parent_on d e)).1))

theorem Gall.arms_eq (p : N.Gall s h l m) : N.ArmTarget x h ↔ x ∈ l ∨ x ∈ m := by
  constructor
  · rintro ⟨_,t,r,q,a,b,c,e,i⟩
    have k : N.Gall t h r q := ⟨a,b,c,e⟩
    have eq := p.same_split d lev k
    subst t
    have ne : x ≠ s := by
      rintro rfl
      exact i.elim (k.avoids d).1 (k.swap.avoids d).1
    obtain ⟨sx,xh⟩ := k.through (.inr i)
    rcases p.route d lev xh with y|o|r
    · exact ((k.regular d lev (.inr i) ne) (y.symm ▸ k.hybrid d)).elim
    · exact o.resolve_left ne
    · exact (ne (anti d r sx)).elim
  · exact fun i => ⟨p.hybrid d,s,l,m,p.left,p.right,p.ne,p.disjoint,i⟩

theorem Gall.rank_eq (p : N.Gall s h l m) : N.rank h = N.rank s + l.length + m.length + 1 := by
  have e : N.ancestors h = insert h (N.ancestors s ∪ l.toFinset ∪ m.toFinset) := by
    ext x
    simp only [mem_insert,mem_union,mem_anc,List.mem_toFinset]
    constructor
    · intro k
      rcases p.route d lev k with rfl|(rfl|j|j)|r
      · exact .inl rfl
      · exact .inr (.inl (.inl (.refl _)))
      · exact .inr (.inl (.inr j))
      · exact .inr (.inr j)
      · exact .inr (.inl (.inl r))
    · rintro (rfl|(j|j)|j)
      · exact .refl _
      · exact j.trans p.reaches
      · exact (p.through (.inr (.inl j))).2
      · exact (p.through (.inr (.inr j))).2
  have avoid : ∀ y, N.Below y s → y ∉ l ∧ y ∉ m := by
    intro y k
    have non : ¬(y ∈ l ∨ y ∈ m) := by
      intro r
      have eq := anti d k (p.through (.inr r)).1
      subst y
      exact r.elim (p.avoids d).1 (p.swap.avoids d).1
    exact not_or.mp non
  have keep : h ∉ N.ancestors s ∪ l.toFinset ∪ m.toFinset := by
    have k : ¬N.Below h s := fun t => (p.avoids d).2.2.1 (anti d t p.reaches)
    simp [k,(p.avoids d).2.1,(p.swap.avoids d).2.1]
  have da : Disjoint (N.ancestors s) l.toFinset :=
    Finset.disjoint_left.mpr (fun _ i j => (avoid _ (mem_anc.mp i)).1 (List.mem_toFinset.mp j))
  have db : Disjoint (N.ancestors s ∪ l.toFinset) m.toFinset := by
    apply Finset.disjoint_left.mpr
    intro y i j
    rcases mem_union.mp i with i|i
    · exact (avoid _ (mem_anc.mp i)).2 (List.mem_toFinset.mp j)
    · exact p.disjoint _ (List.mem_toFinset.mp i) (List.mem_toFinset.mp j)
  rw [rank,e,card_insert_of_notMem keep,card_union_of_disjoint db,card_union_of_disjoint da,
    List.toFinset_card_of_nodup (p.avoids d).2.2.2,
    List.toFinset_card_of_nodup (p.swap.avoids d).2.2.2]

end Network

end SparseMasn
