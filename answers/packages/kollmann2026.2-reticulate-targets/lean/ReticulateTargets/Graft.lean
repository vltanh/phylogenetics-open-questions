module

public import ReticulateTargets.Values

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network
namespace Shape
variable {P Q : Shape} {v : ℕ}

lemma listed (P : Shape) (m : v ∈ P.vertices) : v = P.root ∨ ∃ u, (u,v) ∈ P.edges := by
  induction P <;> rw [root] <;> simp [vertices,edges,exists_or] at m ⊢ <;> grind

lemma vertex (P : Shape) (m : v ∈ P.vertices) : v ∈ P.graph.nodes := by
  rcases P.listed m with e|⟨u,f⟩
  · rw [e];exact root_mem _
  exact mem_nodes.mpr (Or.inr (Or.inr ⟨u,f⟩))

def hang (Q : Shape) : Shape → Shape
  | .tip x => if x = Q.root then Q else .tip x
  | .fork r a b => .fork r (Q.hang a) (Q.hang b)
  | .triangle r s h a b => .triangle r s h (Q.hang a) (Q.hang b)
  | .diamond r s t h a b c => .diamond r s t h (Q.hang a) (Q.hang b) (Q.hang c)
  | .shortcut r s t h a b c => .shortcut r s t h (Q.hang a) (Q.hang b) (Q.hang c)

lemma hang_root (Q P : Shape) : (Q.hang P).root = P.root := by
  cases P with
  | tip x => rw [hang];split <;> simp_all [root]
  | _ => rfl

lemma hang_short (p : P.Short) (q : Q.Short) : (Q.hang P).Short := by
  induction P <;> simp only [Short,hang] at p ⊢
  · split <;> simp [Short,q]
  all_goals tauto

def attachAt (Q : Shape) (x : ℕ) := if x = Q.root then Q.vertices else [x]

lemma hang_nd (p : P.vertices.Nodup) (q : Q.vertices.Nodup)
    (l : P.graph.Link Q.graph.root Q.graph) : (P.vertices.flatMap Q.attachAt).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro v _
    unfold attachAt
    split <;> simp [q]
  apply p.pairwise_of_forall_ne
  intro a ha b hb n
  have no {u} (hu : u ∈ P.vertices) (ne : u ≠ Q.root) : u ∉ Q.vertices :=
    fun m => ne (l.apart _ (P.vertex hu) (Q.vertex m))
  change (Q.attachAt a).Disjoint (Q.attachAt b)
  by_cases e : a = Q.root
  · subst a
    simp [attachAt,n.symm,no hb n.symm]
  by_cases f : b = Q.root
  · subst b
    simp [attachAt,e,no ha e]
  simp [attachAt,e,f,n.symm]

def Clear (Q P : Shape) := ∀ u w, (u,w) ∈ P.edges → u ≠ Q.root

lemma hang_vertices (h : Clear Q P) : (Q.hang P).vertices = P.vertices.flatMap Q.attachAt := by
  induction P with
  | tip x => by_cases e : x = Q.root <;> simp [hang,vertices,attachAt,e]
  | fork r A B ia ib =>
    have c : r ≠ Q.root := h _ A.root (by simp [edges])
    have a := ia (fun u w t => h u w (by simp [edges,t]))
    have b := ib (fun u w t => h u w (by simp [edges,t]))
    simp [hang,vertices,a,b,attachAt,c]
  | triangle r s v A B ia ib =>
    have c : r ≠ Q.root := h _ v (by simp [edges])
    have d : s ≠ Q.root := h _ A.root (by simp [edges])
    have e : v ≠ Q.root := h _ B.root (by simp [edges])
    have a := ia (fun u w t => h u w (by simp [edges,t]))
    have b := ib (fun u w t => h u w (by simp [edges,t]))
    simp [hang,vertices,a,b,attachAt,c,d,e]
  | diamond r s t v A B C ia ib ic | shortcut r s t v A B C ia ib ic =>
    have c : r ≠ Q.root := h _ s (by simp [edges])
    have d : s ≠ Q.root := h _ A.root (by simp [edges])
    have e : t ≠ Q.root := h _ B.root (by simp [edges])
    have f : v ≠ Q.root := h _ C.root (by simp [edges])
    have a := ia (fun u w j => h u w (by simp [edges,j]))
    have b := ib (fun u w j => h u w (by simp [edges,j]))
    have z := ic (fun u w j => h u w (by simp [edges,j]))
    simp [hang,vertices,a,b,z,attachAt,c,d,e,f]


lemma hang_member (h : Clear Q P) (e : Arc) :
    e ∈ (Q.hang P).edges ↔ e ∈ P.edges ∨ Q.root ∈ P.vertices ∧ e ∈ Q.edges := by
  induction P with
  | tip x =>
    by_cases q : x = Q.root
    · subst x;simp [hang,vertices,edges]
    simp [hang,vertices,edges,q,Ne.symm q]
  | fork r A B ia ib =>
    have c := h r A.root (by simp [edges])
    have a := ia (fun u w t => h u w (by simp [edges,t]))
    have b := ib (fun u w t => h u w (by simp [edges,t]))
    simp only [hang,vertices,edges,hang_root,mem_union,a,b,List.mem_append,List.mem_singleton]
    grind
  | triangle r s v A B ia ib =>
    have c := h r v (by simp [edges])
    have d := h s A.root (by simp [edges])
    have m := h v B.root (by simp [edges])
    have a := ia (fun u w t => h u w (by simp [edges,t]))
    have b := ib (fun u w t => h u w (by simp [edges,t]))
    simp only [hang,vertices,edges,hang_root,mem_union,a,b,List.mem_append,List.mem_cons,
      List.not_mem_nil]
    grind
  | diamond r s t v A B C ia ib ic | shortcut r s t v A B C ia ib ic =>
    have c := h r s (by simp [edges])
    have d := h s A.root (by simp [edges])
    have m := h t B.root (by simp [edges])
    have f := h v C.root (by simp [edges])
    have a := ia (fun u w j => h u w (by simp [edges,j]))
    have b := ib (fun u w j => h u w (by simp [edges,j]))
    have z := ic (fun u w j => h u w (by simp [edges,j]))
    simp only [hang,vertices,edges,hang_root,mem_union,a,b,z,List.mem_append,List.mem_cons,
      List.not_mem_nil]
    grind

lemma grafted (p : P.vertices.Nodup) (q : Q.vertices.Nodup)
    (l : P.graph.Link Q.graph.root Q.graph) :
    (Q.hang P).vertices.Nodup ∧ (Q.hang P).graph = P.graph.fill Q.graph.root Q.graph := by
  have clear : Clear Q P := fun _ _ e => l.not_tail e
  have hm : Q.root ∈ P.vertices := P.on_list (mem_leaf.mp l.hole).1
  rw [hang_vertices clear,fill_self_root]
  refine ⟨hang_nd p q l,Network.ext (hang_root Q P) ?_⟩
  ext e
  exact (hang_member clear e).trans (by simp [hm,graph])

end Shape
end
end ReticulateTargets
