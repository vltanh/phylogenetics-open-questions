module

public import ExplicitCover.Steps

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}

lemma Effective.members (h : Effective T S) (m : p ∈ S) :
    p.1 ∈ T.leaves ∧ p.2 ∈ T.leaves := by
  induction S generalizing T with
  | nil => simp at m
  | cons q S ih =>
    rw [Effective] at h
    rcases List.mem_cons.mp m with rfl|k
    · exact support h.1
    exact ⟨T.pick_subset q (ih h.2 k).1, T.pick_subset q (ih h.2 k).2⟩

lemma survives (nd : T.labels.Nodup) (h : x ∈ T.leaves)
    (m : Effective T S) (r : T.reduce S = tip y) :
    x = y ∨ ∃ q ∈ S, q.1 = x := by
  induction S generalizing T with
  | nil =>
    simp only [reduce_nil] at r
    subst T
    left
    simpa using h
  | cons p S ih =>
    rw [Effective] at m
    by_cases e : p.1 = x
    · exact .inr ⟨p, List.mem_cons_self, e⟩
    obtain ⟨d,_,f⟩ := step nd m.1
    have z : x ∈ (T.pick p).leaves := by rw [f]; exact mem_erase.mpr ⟨Ne.symm e,h⟩
    rcases ih d z m.2 r with k|⟨q,hq,l⟩
    · exact .inl k
    exact .inr ⟨q, List.mem_cons_of_mem _ hq, l⟩

lemma last_of_reduce (nd : T.labels.Nodup) (m : Effective T (p::S))
    (r : T.reduce (p::S) = tip y) : (p::S).getLast?.map Prod.snd = some y := by
  induction S generalizing T p with
  | nil =>
    rw [Effective] at m
    have h := (support m.1).2
    obtain ⟨_,ne,f⟩ := step nd m.1
    have z : p.2 ∈ (T.pick p).leaves := by rw [f]; exact mem_erase.mpr ⟨ne.symm,h⟩
    change T.pick p = tip y at r
    rw [r,tip_leaves,mem_singleton] at z
    exact congrArg some z
  | cons q S ih =>
    rw [Effective] at m
    rw [List.getLast?_cons_cons]
    exact ih (step nd m.1).1 m.2 r

lemma minimal_rules (nd : T.labels.Nodup) (m : Effective T S)
    (r : T.reduce S = tip y) : CPS T.leaves S ∧ TreeChildSequence S := by
  induction S generalizing T with
  | nil => exact ⟨⟨by simp,trivial⟩,trivial⟩
  | cons p S ih =>
    rw [Effective] at m
    obtain ⟨d,ne,f⟩ := step nd m.1
    have h := support m.1
    obtain ⟨⟨ok,cond⟩,tc⟩ := ih d m.2 r
    refine ⟨⟨?_,?_,cond⟩,?_,tc⟩
    · intro q k
      rcases List.mem_cons.mp k with rfl|k
      · exact ⟨ne,h⟩
      exact ⟨(ok q k).1,T.pick_subset p (ok q k).2.1,T.pick_subset p (ok q k).2.2⟩
    · cases S with
      | nil => exact .inl rfl
      | cons q S =>
        have z : p.2 ∈ (T.pick p).leaves := by rw [f]; exact mem_erase.mpr ⟨ne.symm,h.2⟩
        rcases survives d z m.2 r with eq|⟨t,ht,ht'⟩
        · left
          rw [last_of_reduce d m.2 r,Option.getD_some]
          exact eq.symm
        exact .inr ⟨t,ht,ht'⟩
    intro q hq
    have e := (ok q hq).2.2
    rw [f] at e
    exact (mem_erase.mp e).1

lemma shortest_aux (nd : T.labels.Nodup) (r : T.reduce S = tip y) :
    T.leaves.card ≤ S.length + 1 ∧ (Effective T S ↔ S.length + 1 = T.leaves.card) := by
  induction S generalizing T with
  | nil => simp only [reduce_nil] at r; subst T; simp [Effective]
  | cons p S ih =>
    rw [Effective,List.length_cons]
    by_cases h : T.pick p = T
    · rw [reduce_cons,h] at r
      have e := (ih nd r).1
      simp only [h,ne_eq,not_true_eq_false,false_and,false_iff]
      omega
    obtain ⟨d,_,f⟩ := step nd h
    obtain ⟨a,b⟩ := ih d r
    rw [f, card_erase_of_mem (support h).1] at a b
    have : 0 < T.leaves.card := card_pos.mpr ⟨_,(support h).1⟩
    rw [b, and_iff_right h]
    omega

/-- `lem:shortest` Effective reductions are shortest CPSs and satisfy the tree-child rule. -/
theorem Proof.shortest (T : Tree) (ht : T.labels.Nodup) (S : List Pick) :
    (Minimal T S ↔ CPS T.leaves S ∧ S.length + 1 = T.leaves.card ∧
      ∃ y, T.reduce S = tip y) ∧
    (Minimal T S → TreeChildSequence S) ∧
    (∀ y, T.reduce S = tip y → T.leaves.card ≤ S.length + 1) := by
  refine ⟨⟨?_,?_⟩,?_,fun _ r => (shortest_aux ht r).1⟩
  · rintro ⟨m,y,r⟩
    exact ⟨(minimal_rules ht m r).1,(shortest_aux ht r).2.mp m,y,r⟩
  · rintro ⟨_,d,y,r⟩
    exact ⟨(shortest_aux ht r).2.mpr d,y,r⟩
  rintro ⟨m,y,r⟩
  exact (minimal_rules ht m r).2

end ExplicitCover
