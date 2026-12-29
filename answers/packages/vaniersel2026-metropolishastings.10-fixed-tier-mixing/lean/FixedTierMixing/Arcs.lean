module

public import FixedTierMixing.EditDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {A B : ArcBag} {x y z : ℕ}

lemma simple_add (h : A.Nodup) (fresh : (x,y) ∉ A) : (A + arc x y).Nodup := by
  rw [arc,add_comm,Multiset.singleton_add,Multiset.nodup_cons]
  exact ⟨fresh,h⟩

lemma add_sink (g : SimpleDAG A) (fresh : (x,y) ∉ A) (sink : noExit A y)
    (ne : x ≠ y) : SimpleDAG (A + arc x y) := by
  obtain ⟨h,m,f,bound,lt⟩ := g
  refine ⟨simple_add h fresh,m+1,fun v => if v = y then m else f v,?_,?_⟩
  · intro v
    dsimp only
    split
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (bound v)
  intro u v e
  dsimp only
  rcases Multiset.mem_add.mp e with e|e
  · have h : u ≠ y := fun eq => sink v (eq ▸ e)
    rw [ite_eq_right h]
    split
    · exact bound u
    exact lt _ _ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp e)
  rw [ite_eq_right ne,ite_eq_left rfl]
  exact bound _

lemma bypass (g : SimpleDAG B) (sub : ∀ e, e ∈ A → e ∈ B)
    (simple : A.Nodup) (fresh : (x,z) ∉ A) (inArc : (x,y) ∈ B) (outArc : (y,z) ∈ B) :
    SimpleDAG (A + arc x z) := by
  obtain ⟨_,m,f,bound,lt⟩ := g
  refine ⟨simple_add simple fresh,m,f,bound,?_⟩
  intro u v e
  rcases Multiset.mem_add.mp e with e|e
  · exact lt _ _ (sub _ e)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.mp e)
  exact (lt _ _ inArc).trans (lt _ _ outArc)

lemma earlier {B : ArcBag} (nd : (A + B).Nodup) : A.Nodup :=
  (Multiset.nodup_add.mp nd).1

lemma keep_exit (h : noExit A x) (ne : y ≠ x) : noExit (A + arc y z) x := by
  intro v
  simp [arc,h v,Ne.symm ne]

lemma keep_entry (h : noEntry A x) (ne : z ≠ x) : noEntry (A + arc y z) x := by
  intro v
  simp [arc,h v,Ne.symm ne]

lemma head_legal (h : HeadEdit A B) (g : SimpleDAG B) :
    Legal A B ∧ HeadEdit B A := by
  obtain ⟨M,u,v,p,c,q,b,rfl,rfl⟩ := h
  refine ⟨⟨g,?_,?_⟩,M,u,v,q,b,p,c,?_,?_⟩
  all_goals simp only [arc,Multiset.map_add,Multiset.map_singleton]
  all_goals ac_rfl

lemma tail_legal (h : TailEdit A B) (g : SimpleDAG B) :
    Legal A B ∧ TailEdit B A := by
  cases h with
  | atHost M p t s d q c =>
    refine ⟨⟨g,?_,?_⟩,?_⟩
    · simp only [arc,Multiset.map_add,Multiset.map_singleton]; ac_rfl
    · simp only [arc,Multiset.map_add,Multiset.map_singleton]; ac_rfl
    convert TailEdit.atHost M q t s c p d using 1 <;> ac_rfl

end FixedTierMixing.Proof
