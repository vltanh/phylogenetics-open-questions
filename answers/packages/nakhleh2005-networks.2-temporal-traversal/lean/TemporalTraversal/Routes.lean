module

public import TemporalTraversal.Support
public import TemporalTraversal.RouteDefs

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

section
variable {α β : Type} {R : α → α → Prop} {S : β → β → Prop} {i j l : α}

lemma Route.single (h : R i j) : Route R 1 i j :=
  .advance h (.stay 0 _)

lemma Route.slack (h : Route R n i j) (e : n ≤ m) : Route R m i j := by
  induction h generalizing m with
  | stay => exact .stay ..
  | advance q _ ih =>
    cases m with
    | zero => omega
    | succ _ => exact .advance q (ih (by omega))

lemma Route.join (h : Route R n i j) (q : Route R m j l) : Route R (n+m) i l := by
  induction h with
  | stay => exact q.slack (by omega)
  | advance p _ ih =>
    rw [Nat.succ_add]
    exact .advance p (ih q)

lemma Route.within (h : Route R n i j) : ReflTransGen R i j := by
  induction h with
  | stay => exact .refl
  | advance p _ ih => exact .head p ih

lemma Route.map (h : Route R n i j) (f : α → β)
    (s : ∀ a b, R a b → S (f a) (f b)) : Route S n (f i) (f j) := by
  induction h with
  | stay => exact .stay ..
  | advance p _ ih => exact .advance (s _ _ p) ih

end

omit [DecidableEq X] in
lemma OneRank.symm (h : OneRank s r) : OneRank r s := by
  obtain ⟨l,t,u,v,a,b,c,d,e⟩ := h
  exact ⟨l,t,v,u,a,b,c.symm,e,d⟩

lemma TierMove.flip (h : TierMove A k s r) : TierMove A k r s :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

lemma Path.rev (h : Path A k m s r) : Path A k m r s := by
  induction h with
  | stay => exact .stay ..
  | advance p _ ih => exact ih.join (.single p.flip)

lemma InTier.pre (h : InTier B k s) (g : Step e A B) : InTier A (k+credit e) (A :: s) := by
  obtain ⟨t,rfl⟩ := h.form
  obtain ⟨events,d,rfl⟩ := h
  exact ⟨_,.cons g d,by cases e <;> simp [credit]⟩

omit [DecidableEq X] in
lemma OneRank.pre (h : OneRank s r) (A : Family X) : OneRank (A :: s) (A :: r) := by
  obtain ⟨l,t,u,v,_,b,c,rfl,rfl⟩ := h
  exact ⟨A :: l,t,u,v,List.cons_ne_nil _ _,b,c,rfl,rfl⟩

lemma Path.pre (h : Path B k n s r) (g : Step e A B) :
    Path A (k+credit e) n (A :: s) (A :: r) :=
  h.map (S:=TierMove A (k+credit e)) (List.cons A)
    fun _ _ m => ⟨m.1.pre g,m.2.1.pre g,m.2.2.pre A⟩

lemma join_head (h : InTier A k (A :: B :: r)) (g : InTier A k (A :: C :: r)) (ne : r ≠ []) :
    Path A k 1 (A :: B :: r) (A :: C :: r) := by
  by_cases e : B = C
  · subst C;exact .stay ..
  exact .single ⟨h,g,[A],r,B,C,by simp,ne,e,rfl,rfl⟩

lemma Good.spine_ok (h : Good w) (ne : w ≠ []) (ok : k ≤ w.length - 2) :
    InTier w.toFinset k (spine k w) := by
  induction w using (measure (fun t : List (Cluster X) => t.length)).wf.induction generalizing k with
  | h w ih =>
    match w with
    | [] => contradiction
    | [a] =>
      have : k = 0 := by simp at ok; exact ok
      subst k; rw [spine,List.toFinset_cons,List.toFinset_nil]
      exact ⟨[],.done _,by simp⟩
    | a :: b :: w =>
      cases k with
      | zero =>
        rw [spine]
        exact (ih _ (show ((a ∪ b) :: w).length < (a :: b :: w).length from by simp)
          h.combine (by simp) (Nat.zero_le _)).pre h.tree
      | succ k =>
        cases w with
        | nil => simp at ok
        | cons c t =>
          rw [spine]
          simp only [List.length_cons] at ok
          exact (ih _ (show ((a ∪ c) :: (b ∪ c) :: t).length < (a :: b :: c :: t).length from by simp)
            h.pair (by simp) (show k ≤ _ from by simp;omega)).pre h.retic

lemma spine_ne (ne : w ≠ []) (k : ℕ) : spine k w ≠ [] := by
  cases w with
  | nil => contradiction
  | cons a t =>
    match t with
    | [] => simp [spine]
    | [b] => cases k <;> rw [spine] <;> simp
    | b :: c :: l => cases k <;> rw [spine] <;> simp
end TemporalTraversal
