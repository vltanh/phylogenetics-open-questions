module

public import TemporalTraversal.Blocks

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation


variable {X : Type} [DecidableEq X] {A B S T U V : Family X}
    {d j : Block X} {u v : Cluster X} {x : X}
    {allow : Block X → Prop} {key : Block X → ℕ} {ds es : List (Block X)}
    {limit k m n : ℕ}

lemma Schedule.outcome (h : Schedule allow key S A ds T B)
    (g : Schedule allow key S A (ds ++ es) U V) : Schedule allow key T B es U V := by
  induction h with
  | done => exact g
  | cons _ _ _ _ _ ih =>
    cases g with
    | cons _ _ _ _ w => exact ih w

lemma Schedule.bound (h : Schedule allow key S A ds T B)
    (p : Private A) (lim : ∀ d, allow d → d.weight ≤ limit) :
    (ds.map Block.weight).sum ≤ capacity limit A.card := by
  induction h with
  | done => simp
  | @cons d S A T B ds a g r _ _ ih =>
    obtain ⟨q,len⟩ := block_state p r
    have y := ih q
    have l : d.weight ≤ min ((d.fire A).card - 1) limit := by
      have u := card_le_card r
      refine le_min ?_ (lim _ a)
      unfold Block.weight;omega
    rw [len,capacity,List.map_cons,List.sum_cons]
    omega

lemma pick_block (rich : Rich allow limit) (n : 2 ≤ B.card)
    (f : ∃ y ∈ B, y ∉ T) (a : k ≤ B.card-2) (b : k ≤ limit) :
    ∃ d, allow d ∧ d.Proper ∧ d.inputs ⊆ B ∧ ¬ d.inputs ⊆ T ∧ d.weight = k := by
  obtain ⟨y,m,h⟩ := f
  obtain ⟨t,s,q⟩ := exists_subset_card_eq (show k+1 ≤ (B.erase y).card by
    rw [card_erase_of_mem m];omega)
  have e : (insert y t).card = k + 2 := by
    rw [card_insert_of_notMem (fun p => (mem_erase.mp (s p)).1 rfl),q]
  obtain ⟨d,i,j,v⟩ := rich (insert y t) (by omega) (by omega)
  refine ⟨d,i,j,?_,?_,?_⟩
  · rw [v]; exact insert_subset m (s.trans (erase_subset _ _))
  · intro u; exact h (u (by simp [v]))
  rw [Block.weight,v,e,Nat.add_sub_cancel]

lemma Schedule.finish (h : Schedule allow key S A ds T B)
    (p : Private B) (tr : Tracked T B) (f : ∃ y ∈ B, y ∉ T)
    (rich : Rich allow limit) (ok : k ≤ capacity limit B.card) :
    ∃ es U V, Schedule allow key S A (ds ++ es) U V ∧ V.card = 1 ∧
      (es.map Block.weight).sum = k := by
  generalize eq : B.card = n at *
  induction n generalizing B T ds k with
  | zero =>
    have : B.Nonempty := ⟨_,f.choose_spec.1⟩
    have := card_pos.mpr this
    omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp [capacity] at ok
      exact ⟨[],T,B,by simpa using h,eq,by simp [ok]⟩
    rw [capacity] at ok
    let j := k - capacity limit n
    obtain ⟨d,i,g,r,z,w⟩ := pick_block rich (by omega) f (k:=j)
      (by unfold j;omega) (by unfold j;omega)
    obtain ⟨v,sz,x,y⟩ := Proof.block_progress _ _ _ p tr g r
    have len : (d.fire B).card = n := by omega
    obtain ⟨es,U,V,m,u,l⟩ := ih (h.attach i g r z) v x y (k:=k-j) len (by unfold j;omega)
    exact ⟨d :: es,U,V,by simpa using m,u,by rw [List.map_cons,List.sum_cons,w,l];unfold j;omega⟩

namespace Proof

/-- Only one ordering of the same decorated events can be greedy (`lem:order`). -/
theorem unique_schedule {X : Type} [DecidableEq X]
    (allow : Block X → Prop) (key : Block X → ℕ)
    (A T B U V : Family X) (ds es : List (Block X))
    (h : Schedule allow key ∅ A ds T B)
    (g : Schedule allow key ∅ A es U V) (eq : ds.Perm es) : ds = es := by
  exact h.identical g eq

/-- Exact residual feasibility for greedy prefixes (`thm:extend`). -/
theorem schedule_extension {X : Type} [DecidableEq X]
    (allow : Block X → Prop) (key : Block X → ℕ)
    (limit : ℕ) (rich : Rich allow limit) (lim : ∀ d, allow d → d.weight ≤ limit)
    (A T B : Family X) (ds : List (Block X)) (k : ℕ)
    (p : Private A) (a : A.Nonempty) (h : Schedule allow key ∅ A ds T B) :
    (∃ es U V, Schedule allow key ∅ A (ds ++ es) U V ∧ V.card = 1 ∧
        (es.map Block.weight).sum = k) ↔ k ≤ capacity limit B.card := by
  obtain ⟨x,i⟩ := a
  obtain ⟨q,t,f⟩ := h.trace p (by intro u m;simp at m) ⟨x,i,by simp⟩
  constructor
  · rintro ⟨es,U,V,g,_,rfl⟩
    exact (h.outcome g).bound q lim
  exact h.finish q t f rich

end Proof
end TemporalTraversal
