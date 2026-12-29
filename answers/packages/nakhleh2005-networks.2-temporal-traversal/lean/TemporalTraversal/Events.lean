module

public import TemporalTraversal.Privacy

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

lemma input_tree {A : Family X} (p : a ∈ A) (q : b ∈ A) (ab : a ≠ b) :
    ∃ w : List (Cluster X), (a :: b :: w).Nodup ∧ (a :: b :: w).toFinset = A := by
  refine ⟨((A.erase a).erase b).toList,?_,?_⟩
  · simp [ab,Finset.nodup_toList]
  ext u
  simp
  grind

lemma input_ret {A : Family X} (p : a ∈ A) (q : b ∈ A) (r : c ∈ A)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ w : List (Cluster X), (a :: b :: c :: w).Nodup ∧ (a :: b :: c :: w).toFinset = A := by
  refine ⟨(((A.erase a).erase b).erase c).toList,?_,?_⟩
  · simp [ab,ac,bc,Finset.nodup_toList]
  ext u
  simp
  grind

lemma Step.unpack (p : Private A) (s : Step e A B) :
    (∃ a b w, e = .tree ∧ Good (a :: b :: w) ∧
      A = (a :: b :: w).toFinset ∧ B = ((a ∪ b) :: w).toFinset) ∨
    (∃ a b c w, e = .reticulation ∧ Good (a :: b :: c :: w) ∧
      A = (a :: b :: c :: w).toFinset ∧ B = ((a ∪ c) :: (b ∪ c) :: w).toFinset) := by
  cases e with
  | tree =>
    obtain ⟨a,ha,b,hb,n,rfl⟩ := s
    obtain ⟨w,g,rfl⟩ := input_tree ha hb n
    have h : Good (a :: b :: w) := ⟨g,p⟩
    obtain ⟨⟨ab,na⟩,nb,_⟩ := by simpa only [List.nodup_cons,List.mem_cons,not_or] using g
    exact .inl ⟨a,b,w,rfl,h,rfl,by simp [n,na,nb]⟩
  | reticulation =>
    obtain ⟨a,ha,c,hc,b,hb,ac,ab,cb,rfl⟩ := s
    obtain ⟨w,g,rfl⟩ := input_ret ha hb hc ab ac cb.symm
    obtain ⟨_,na,nb,nc⟩ : True ∧ a ∉ w ∧ b ∉ w ∧ c ∉ w := by
      simp only [List.nodup_cons,List.mem_cons,not_or] at g
      exact ⟨trivial,g.1.2.2,g.2.1.2,g.2.2.1⟩
    refine .inr ⟨a,b,c,w,rfl,⟨g,p⟩,rfl,?_⟩
    simp [ab,ac,na,union_comm c b]
    rw [insert_comm b c];simp [cb,nb,nc]
    exact insert_comm ..

lemma Good.count (h : Good w) : w.toFinset.card = w.length :=
  List.toFinset_card_of_nodup h.1

namespace Proof

/-- Width and private labels (`lem:private`). -/
theorem step_private {X : Type} [DecidableEq X] (A B : Family X) (e : Event)
    (hA : Private A) (h : Step e A B) :
    Private B ∧ A.card = B.card + 1 := by
  rcases h.unpack hA with ⟨_,_,_,_,g,rfl,rfl⟩|⟨_,_,_,_,_,g,rfl,rfl⟩
  · exact ⟨g.combine.2,by rw [g.count,g.combine.count];rfl⟩
  exact ⟨g.pair.2,by rw [g.count,g.pair.count];rfl⟩

end Proof
end TemporalTraversal
