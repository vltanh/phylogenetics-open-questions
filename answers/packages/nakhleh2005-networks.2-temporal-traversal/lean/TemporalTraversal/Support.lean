module

public import TemporalTraversal.Events

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma Good.not_union (h : Good w) (ha : a ∈ w) (hb : b ∈ w) (ne : a ≠ b) : a ∪ b ∉ w := by
  obtain ⟨x,hx,i⟩ := h.fresh ha
  obtain ⟨y,hy,j⟩ := h.fresh hb
  exact fun q => ne ((i _ q (mem_union_left _ hx)).symm.trans (j _ q (mem_union_right _ hy)))

lemma Good.drop_tree (g : Good (a :: b :: w)) :
    (a :: b :: w).toFinset \ ((a ∪ b) :: w).toFinset = {a,b} := by
  obtain ⟨⟨ab,na⟩,nb,_⟩ := by simpa only [List.nodup_cons,List.mem_cons,not_or] using g.1
  have t := g.not_union (a:=a) (b:=b) (by simp) (by simp) ab
  simp only [List.mem_cons,not_or] at t
  ext i
  simp
  grind

lemma Good.drop_ret (g : Good (a :: b :: c :: w)) :
    (a :: b :: c :: w).toFinset \ ((a ∪ c) :: (b ∪ c) :: w).toFinset = {a,b,c} := by
  obtain ⟨⟨ab,ac,na⟩,⟨bc,nb⟩,nc,_⟩ := by
    simpa only [List.nodup_cons,List.mem_cons,not_or] using g.1
  have t := g.not_union (a:=a) (b:=c) (by simp) (by simp) ac
  have u := g.not_union (a:=b) (b:=c) (by simp) (by simp) bc
  simp only [List.mem_cons,not_or] at t u
  ext i
  simp
  grind

lemma Step.drops (s : Step e A B) (p : Private A) :
    (A \ B).card = 2 + (if e = .reticulation then 1 else 0) := by
  rcases s.unpack p with ⟨_,_,_,rfl,g,rfl,rfl⟩|⟨_,_,_,_,rfl,g,rfl,rfl⟩
  · obtain ⟨⟨ab,_⟩,_⟩ := by simpa only [List.nodup_cons,List.mem_cons,not_or] using g.1
    rw [g.drop_tree];simp [ab]
  obtain ⟨⟨ab,ac,_⟩,⟨bc,_⟩,_⟩ := by
    simpa only [List.nodup_cons,List.mem_cons,not_or] using g.1
  rw [g.drop_ret];simp [ab,ac,bc]

lemma Step.unique (s : Step e A B) (t : Step f A B) (p : Private A) : e = f := by
  have q := (s.drops p).symm.trans (t.drops p)
  cases e <;> cases f <;> simp_all

variable {l₁ l₂ es : List Event}

lemma Completed.unique (s : Completed A l₁ r) (t : Completed A l₂ r) (p : Private A) :
    l₁ = l₂ := by
  induction s generalizing l₂ with
  | done l =>
    generalize ({l} : Family X) = A at t
    cases t; rfl
  | cons h q ih =>
    cases t with
    | cons f g =>
      rw [h.unique f p,ih g (Proof.step_private _ _ _ p h).1]

instance : LawfulBEq Event where
  eq_of_beq := by intro x y;cases x <;> cases y <;> decide
  rfl := by intro x; cases x <;> decide

lemma Completed.limit (h : Completed A es s) (p : Private A) :
    es.count .reticulation ≤ A.card - 2 := by
  induction h with
  | done => simp
  | @cons A B e es t h q ih =>
    obtain ⟨priv,eq⟩ := Proof.step_private _ _ _ p h
    have i := ih priv
    have ge := card_le_card (show A \ B ⊆ A from sdiff_subset)
    rw [h.drops p] at ge
    rw [List.count_cons]
    cases e <;> simp only [beq_iff_eq,reduceCtorEq,ite_true,ite_false] at ge ⊢ <;> omega

lemma Completed.form (h : Completed A es s) : ∃ t, s = A :: t := by
  cases h <;> exact ⟨_,rfl⟩

lemma InTier.form (h : InTier A k s) : ∃ t, s = A :: t :=
  h.choose_spec.1.form
end TemporalTraversal
