module

public import LevelOneCover.Agreement
public import LevelOneCover.Concrete
public import LevelOneCover.Main

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

namespace Counter

lemma first : stack.pick (2,4) ≠ stack ∧
    (stack.pick (2,4)).pick (2,0) ≠ stack.pick (2,4) ∧
    (stack.pick (2,4)).pick (2,3) ≠ stack.pick (2,4) := by
  have k := start_arcs
  rw [play_eq graph] at k
  obtain ⟨_,s⟩ := plays_iff.mp k.1
  obtain ⟨_,u⟩ := plays_iff.mp k.2.1
  obtain ⟨_,v⟩ := plays_iff.mp k.2.2
  exact ⟨s.changes,u.changes,v.changes⟩

lemma extend (d : fork.Restricts (T.pick (2,4)) ∨ arm.Restricts (T.pick (2,4))) :
    CommonSurvives stack T := by
  rcases d with q|q
  · obtain ⟨S,m,t,w⟩ := (q.skip (2,0)).common
    have e := left_step
    rw [play_eq graph,play_eq (graph.pick _)] at e
    rw [←e] at m w
    exact ⟨(2,4)::(2,0)::S,(m.cons (graph.pick _) first.2.1).cons graph first.1,t,w⟩
  obtain ⟨S,m,t,w⟩ := (q.skip (2,3)).common
  have e := right_step
  rw [play_eq graph,play_eq (graph.pick _)] at e
  rw [←e] at m w
  exact ⟨(2,4)::(2,3)::S,(m.cons (graph.pick _) first.2.2).cons graph first.1,t,w⟩

lemma masks (s : Y ⊆ {0,1,2,3,4}) (q : 2 ∈ Y → 4 ∉ Y) :
    Y ⊆ {0,1,3,4} ∨ Y ⊆ {1,2,3} ∨ Y ⊆ {0,2,3} ∨ Y ⊆ {0,1,2} ∨ Y = {0,1,2,3} := by
  simp only [Finset.subset_iff,mem_insert,mem_singleton,Finset.ext_iff] at s ⊢
  grind

lemma step_mask (d : side.Restricts T) : 2 ∈ (T.pick (2,4)).leaves → 4 ∉ (T.pick (2,4)).leaves := by
  intro a k
  have sub := d.tree.1.pick_subset (2,4)
  have eq := d.cherry (u := 9) (x := 2) (y := 4)
    (by unfold E arcRel;decide +kernel) (by unfold E arcRel;decide +kernel)
    (by decide) (sub a) (sub k)
  rw [eq] at a
  exact (mem_erase.mp a).1 rfl

lemma side_case (d : side.Restricts T) (n : ¬CommonMinimal stack T) :
    (T.pick (2,4)).leaves = {0,1,2,3} := by
  have q := d.skip (2,4)
  have t := q.inside
  rw [show side.leaves = {0,1,2,3,4} from by decide +kernel] at t
  rcases masks t (step_mask d) with s|s|s|s|s
  · exact (n (extend (.inl (q.limit fork_tree s (by decide +kernel)
      (by decide +kernel) without_third))).to_hit).elim
  · exact (n (extend (.inr (q.limit arm_tree s (by decide +kernel)
      (by decide +kernel) without_first))).to_hit).elim
  · exact (n (extend (.inr (q.limit arm_tree s (by decide +kernel)
      (by decide +kernel) without_second))).to_hit).elim
  · exact (n (extend (.inl (q.limit fork_tree s (by decide +kernel)
      (by decide +kernel) without_fourth))).to_hit).elim
  exact s

lemma failure (d : stack.Displays T) :
    ¬CommonMinimal stack T ↔
      T.leaves = quartet.leaves ∧ T.deck T.leaves = quartet.deck quartet.leaves := by
  constructor
  · intro n
    obtain ⟨A,a,u⟩ := d.extend graph
    rcases full _ a with s|s|s
    · rw [s] at u
      exact (n (extend (.inl (u.skip _))).to_hit).elim
    · rw [s] at u
      exact (n (extend (.inr (u.skip _))).to_hit).elim
    rw [s] at u
    have q := side_case u n
    have z : T.pick (2,4) = T := by
      by_contra k
      rw [d.1.drop_iff k] at q
      have m : 2 ∈ T.leaves.erase 2 := by rw [q];simp
      exact (mem_erase.mp m).1 rfl
    rw [z] at q
    have t := u.limit quartet_shown.1 q.subset (by decide +kernel) (by decide +kernel) without_fifth
    have e : T.leaves = quartet.leaves := q.trans (by decide +kernel)
    exact ⟨e,t.equal.symm.trans (by rw [e])⟩
  rintro ⟨e,q⟩ r
  have t : T.Restricts quartet := ⟨d.1,quartet_shown.1,e.symm.subset,by rw [←e];exact q.trans (by rw [e])⟩
  exact bad (t.transfer e ((survives_iff graph d.1.1 d.2.1).mp r)).to_hit

lemma all_other (d : stack.Displays T) (k : T.leaves.card ≠ 4) : CommonMinimal stack T := by
  by_contra n
  exact k (congrArg Finset.card ((failure d).mp n).1 |>.trans (by decide +kernel))

end Counter

end
end LevelOneCover
