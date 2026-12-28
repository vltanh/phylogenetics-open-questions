module

public import FullTreeClosure.Cherry

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Hierarchy X} {x y : X} {p q : Label X} {s t : Finset X}


lemma wide_of_large (b : 2 < (lca H q).card) : q ∈ wide H := by
  apply wide_of_nonmember
  intro k
  exact b.not_ge ((card_le_card ((law H q).2.2 _ k Subset.rfl)).trans q.property.2)

lemma hit_with (h : q ∈ wide H) (k : x ∈ lca H q) :
    ∃ p ∈ wide H, lca H p = lca H q ∧ x ∈ p.val := by
  obtain ⟨a,b,_,e⟩ := card_eq_two.mp (mem_wide.mp h).1
  have choose (z w : X) (he : q.val = {z,w})
      (u : lca H (edgeLabel x z) ⊆ lca H (edgeLabel x w)) :
      ∃ p ∈ wide H, lca H p = lca H q ∧ x ∈ p.val := by
    let p := edgeLabel x w
    have xz := edge_sub.mp (law H (edgeLabel x z)).2.1
    have xw := edge_sub.mp (law H p).2.1
    have eql : lca H p = lca H q := by
      refine Subset.antisymm ((law H p).2.2 _ (law H q).1 ?_)
        ((law H q).2.2 _ (law H p).1 ?_)
      · exact edge_sub.mpr ⟨k,(law H q).2.1 (by simp [he])⟩
      rw [he]
      exact edge_sub.mpr ⟨u xz.2,xw.2⟩
    exact ⟨p,wide_of_large (eql.symm ▸ wide_size h),eql,edge_mem.mpr (.inl rfl)⟩
  have f := law H (edgeLabel x a)
  have g := law H (edgeLabel x b)
  rcases nested f.1 g.1 (edge_sub.mp f.2.1).1 (edge_sub.mp g.2.1).1 with t|t
  · exact choose a b e t
  exact choose b a (e.trans (pair_comm _ _)) t

open Cherry
open scoped Classical
noncomputable section

variable [Fact (Fintype.card X ≠ 2)]

variable {c e : Cherry H}


def Dropped (H : Hierarchy X) (q : Label X) := ∃ c : Cherry H, omitted c = q

def Small (H : Hierarchy X) (s : Finset X) := ∃ c : Cherry H, s = parent c ∧ s.card = 3

def retained (H : Hierarchy X) (s : Finset X) :=
  (wide H).filter fun p => lca H p = s ∧ ¬ Dropped H p

lemma retained_mem : p ∈ retained H s ↔ p ∈ wide H ∧ lca H p = s ∧ ¬ Dropped H p :=
  mem_filter

lemma alternate_kept (c : Cherry H) : alternate c ∈ retained H (parent c) := by
  refine retained_mem.mpr ⟨(replacement c).1,(replacement c).2,?_⟩
  rintro ⟨e,k⟩
  have j : a e ∈ (alternate c).val := k ▸
    (show a e ∈ (omitted e).val from edge_mem.mpr (.inl rfl))
  rcases edge_mem.mp j with t|t
  · exact not_first c ⟨e,t.symm⟩
  exact (anchor c).2.2 ⟨e,t.symm⟩

lemma other_kept (c : Cherry H) (h : ¬ Small H (parent c)) :
    ∃ p ∈ retained H (parent c), a c ∈ p.val := by
  have k : ¬ parent c ⊆ insert (d c) c.val.val := by
    intro k
    have le := (card_le_card k).trans (card_insert_le _ _)
    have lt := card_lt_card (sub c)
    have eq := c.property.1
    exact h ⟨c,rfl,by omega⟩
  obtain ⟨z,hz,j⟩ := Finset.not_subset.mp k
  obtain ⟨ne,t⟩ := not_or.mp (mt mem_insert.mpr j)
  have f := across (left_mem c) hz t
  have hit : a c ∈ (edgeLabel (a c) z).val := edge_mem.mpr (.inl rfl)
  refine ⟨_,retained_mem.mpr ⟨f.1,f.2,?_⟩,hit⟩
  rintro ⟨e,l⟩
  obtain rfl := identifies (l.symm ▸ hit : a c ∈ (omitted e).val)
  have mz : z ∈ (omitted c).val := l.symm ▸
    (show z ∈ (edgeLabel (a c) z).val from edge_mem.mpr (.inr rfl))
  exact t ((edge_mem.mp mz).resolve_right ne ▸ left_mem c)

lemma retained_covers (h : q ∈ wide H) (k : ¬ Small H (lca H q)) (g : x ∈ lca H q) :
    ∃ p ∈ retained H (lca H q), x ∈ p.val := by
  obtain ⟨p,t,e,j⟩ := hit_with h g
  by_cases f : Dropped H p
  · obtain ⟨c,rfl⟩ := f
    rw [←e,(omission c).2] at k ⊢
    rcases edge_mem.mp j with rfl|rfl
    · exact other_kept c k
    exact ⟨_,alternate_kept c,edge_mem.mpr (.inr rfl)⟩
  exact ⟨_,retained_mem.mpr ⟨t,e,f⟩,j⟩

lemma small_cover (h : q ∈ wide H) (k : lca H q = parent c) (m : (lca H q).card = 3) :
    lca H q ⊆ q.val ∪ c.val.val := by
  have inc : c.val.val ⊆ lca H q := k.symm ▸ (sub c).1
  have ne : ¬ q.val ⊆ c.val.val := by
    intro s
    have e := eq_of_subset_of_card_le s (c.property.1.trans (mem_wide.mp h).1.symm).le
    exact (mem_wide.mp h).2 (e.symm ▸ c.property.2)
  have u : c.val.val ⊂ q.val ∪ c.val.val :=
    ⟨subset_union_right,fun i => ne (Subset.trans subset_union_left i)⟩
  have b := card_lt_card u
  rw [c.property.1] at b
  exact (eq_of_subset_of_card_le (union_subset (law H q).2.1 inc) (by omega)).symm.subset

end

end FullTreeClosureDraft.Proof
