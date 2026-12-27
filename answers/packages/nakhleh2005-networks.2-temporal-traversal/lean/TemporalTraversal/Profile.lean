module

public import TemporalTraversal.Tags

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation

variable {X : Type} [DecidableEq X] {A B C D : Family X} {e f : Event}
    {a b c d u v : Cluster X} {l t w z : List (Cluster X)} {k n m : ℕ}
    {s r q : List (Family X)}

def cover (A : Family X) := A.biUnion id

lemma Step.cover_eq (q : Step e A B) : cover A = cover B := by
  ext i
  cases e with
  | tree =>
    obtain ⟨a,ma,b,mb,_,rfl⟩ := q
    simp only [cover,mem_biUnion,mem_insert,mem_erase,id_eq]
    constructor
    · rintro ⟨z,h,j⟩
      by_cases d : z = a ∨ z = b
      · exact ⟨a ∪ b,Or.inl rfl,by simp only [mem_union];grind⟩
      exact ⟨z,.inr (by grind),j⟩
    rintro ⟨z,rfl|⟨_,_,h⟩,j⟩
    · rcases mem_union.mp j with f|f
      · exact ⟨_,ma,f⟩
      exact ⟨_,mb,f⟩
    exact ⟨_,h,j⟩
  | reticulation =>
    obtain ⟨a,ma,b,mb,c,mc,_,_,_,rfl⟩ := q
    simp only [cover,mem_biUnion,mem_insert,mem_erase,id_eq]
    constructor
    · rintro ⟨z,h,j⟩
      by_cases d : z = a ∨ z = b
      · exact ⟨a ∪ b,.inr (.inl rfl),by simp only [mem_union];grind⟩
      by_cases f : z = c
      · exact ⟨b ∪ c,.inl rfl,mem_union_right _ (f ▸ j)⟩
      exact ⟨z,.inr (.inr (by grind)),j⟩
    rintro ⟨z,rfl|rfl|⟨_,_,_,h⟩,j⟩
    · rcases mem_union.mp j with f|f
      · exact ⟨_,mb,f⟩
      exact ⟨_,mc,f⟩
    · rcases mem_union.mp j with f|f
      · exact ⟨_,ma,f⟩
      exact ⟨_,mb,f⟩
    exact ⟨_,h,j⟩

lemma triple_form (h : Completed A [.tree,.reticulation,.tree] s) :
    ∃ B C, Step .tree A B ∧ Step .reticulation B C ∧
        s = [A,B,C,{cover A}] := by
  cases h with
  | cons x h =>
    cases h with
    | cons y h =>
      cases h with
      | cons z h =>
        cases h with
        | done a =>
          refine ⟨_,_,x,y,?_⟩
          rw [x.cover_eq,y.cover_eq,z.cover_eq]
          simp [cover]

omit [DecidableEq X] in
lemma rank_disjoint {E F : Family X} (h : OneRank [A,B,C,D] [A,E,F,D]) : B = E ∨ C = F := by
  obtain ⟨l,t,x,y,i,_,_,p,q⟩ := h
  match l with
  | [] => contradiction
  | [_] =>
    simp at p q
    grind
  | _ :: _ :: _ =>
    simp at p q
    grind

lemma tr_component (p : Private A)
    (q : ProfileMove A [.tree,.reticulation,.tree] s r) : s[1]? = r[1]? := by
  obtain ⟨x,y,h⟩ := q
  obtain ⟨B,C,b,c,rfl⟩ := triple_form x
  obtain ⟨D,E,d,e,rfl⟩ := triple_form y
  rcases rank_disjoint h with rfl|rfl
  · rfl
  simp [Proof.tree_reticulation_boundary _ _ _ _ p b c d e]

lemma singleton_private [Fintype X] : Private (singletonFamily (X:=X)) := by
  intro s m
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  refine ⟨x,by simp,?_⟩
  intro t n h
  obtain ⟨y,_,rfl⟩ := mem_image.mp n
  simp_all

namespace Proof

/-- Reachability with the profile tree, reticulation, tree (`cor:component`). -/
theorem profile_components {X : Type} [DecidableEq X]
    (A : Family X) (c d : List (Family X)) (p : Private A)
    (hc : Completed A [.tree, .reticulation, .tree] c)
    (hd : Completed A [.tree, .reticulation, .tree] d) :
    Relation.ReflTransGen
      (ProfileMove A [.tree, .reticulation, .tree]) c d ↔ c[1]? = d[1]? := by
  constructor
  · intro h
    clear hc hd
    induction h with
    | refl => rfl
    | tail _ q ih => exact ih.trans (tr_component p q)
  obtain ⟨B,C,_,_,rfl⟩ := triple_form hc
  obtain ⟨D,E,_,_,rfl⟩ := triple_form hd
  intro e
  have f : B = D := by simpa using e
  subst D
  by_cases eq : C = E
  · subst E; exact .refl
  exact .single ⟨hc,hd,[A,B],[{cover A}],C,E,by simp,by simp,eq,rfl,rfl⟩

/-- Indexing the first successor directly (`cor:four`). -/
theorem four_label_indexed
    (c d : List (Family (Fin 4)))
    (hc : Completed singletonFamily [.tree, .reticulation, .tree] c)
    (hd : Completed singletonFamily [.tree, .reticulation, .tree] d) :
    Relation.ReflTransGen
      (ProfileMove singletonFamily [.tree, .reticulation, .tree]) c d ↔
      c[1]? = d[1]? := by
  exact profile_components _ _ _ singleton_private hc hd

/-- Components on four labels identified by the first pair (`cor:four`). -/
theorem four_label_profile_components
    (c d : List (Family (Fin 4)))
    (hc : Completed singletonFamily [.tree, .reticulation, .tree] c)
    (hd : Completed singletonFamily [.tree, .reticulation, .tree] d) :
    Relation.ReflTransGen
      (ProfileMove singletonFamily [.tree, .reticulation, .tree]) c d ↔
      c.tail.head? = d.tail.head? := by
  rw [four_label_indexed c d hc hd]
  obtain ⟨_,_,_,_,rfl⟩ := triple_form hc
  obtain ⟨_,_,_,_,rfl⟩ := triple_form hd
  rfl

end Proof
end TemporalTraversal
