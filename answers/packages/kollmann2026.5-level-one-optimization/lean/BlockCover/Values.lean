module

public import BlockCover.ThreeValues

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section

open scoped Classical

open Network
namespace Shape
variable {A B C : Shape} {G : Network} {L : List ℕ}

lemma to_triple {t : Bool} (h : (L ++ A.vertices ++ B.vertices ++ C.vertices).Nodup)
    (a : A.graph.Binary) (b : B.graph.Binary) (c : C.graph.Binary)
    (u : Uses G (L ++ [A.root,B.root,C.root]))
    (p : Table G A.root B.root C.root t) :
    Triple G A.root A.graph B.root B.graph C.root C.graph := by
  obtain ⟨xy,xz,yz⟩ := p.ne
  have la : A.root ∈ G.leaves := by simp [p.labels]
  have lb : B.root ∈ G.leaves := by simp [p.labels]
  have lc : C.root ∈ G.leaves := by simp [p.labels]
  have ha : (L ++ A.vertices ++ [B.root,C.root]).Nodup := by
    simpa using ((((List.Sublist.refl _).append B.one_root).append C.one_root).nodup h)
  have l := graft ha u la
  have f := uses_next l u
  have hb : (L ++ A.vertices ++ B.vertices ++ [C.root]).Nodup :=
    ((List.Sublist.refl _).append C.one_root).nodup h
  have k := graft hb f (l.next_leaf xy.symm lb)
  have g := uses_next k f
  have z := graft (A := C) (R := []) (L := L ++ A.vertices ++ B.vertices)
    (by simpa using h) g (k.next_leaf yz.symm (l.next_leaf xz.symm lc))
  exact ⟨⟨p.binary,a,b,xy,lb,l,k⟩,c,xz,yz,lc,z⟩

lemma diamond_shape (r s t v : ℕ) (A B C : Shape) :
    (Shape.diamond r s t v A B C).graph =
      triple (Network.diamond r s t v A.root B.root C.root)
        A.root A.graph B.root B.graph C.root C.graph := by
  change _ = (((Network.diamond r s t v A.root B.root C.root).fill A.graph.root A.graph).fill
    B.graph.root B.graph).fill C.graph.root C.graph
  rw [fill_self_root,fill_self_root,fill_self_root]
  rfl

lemma shortcut_shape (r s t v : ℕ) (A B C : Shape) :
    (Shape.shortcut r s t v A B C).graph =
      triple (Network.shortcut r s t v A.root B.root C.root)
        A.root A.graph B.root B.graph C.root C.graph := by
  change _ = (((Network.shortcut r s t v A.root B.root C.root).fill A.graph.root A.graph).fill
    B.graph.root B.graph).fill C.graph.root C.graph
  rw [fill_self_root,fill_self_root,fill_self_root]
  rfl

lemma packs {P : Shape} (h : P.Admissible false) : P.Packed := by
  induction P with
  | tip => trivial
  | fork r X Y ix iy | triangle r s v X Y ix iy =>
    exact ⟨ix h.1,iy h.2⟩
  | shortcut r s t v X Y Z ix iy iz =>
    exact ⟨ix h.1,iy h.2.1,iz h.2.2⟩
  | diamond r s t v X Y Z ix iy iz =>
    exact ⟨ix h.1,iy h.2.1,iz h.2.2.1,Or.inl (h.2.2.2.resolve_left (by decide))⟩

lemma fits {P : Shape} {t : Bool} (h : P.Admissible t) (k : Bool) : P.Nested k := by
  induction P generalizing t k with
  | tip => trivial
  | fork r X Y ix iy | triangle r s v X Y ix iy =>
    exact ⟨ix h.1 _,iy h.2 _,Or.inl (packs h.1)⟩
  | shortcut r s t v X Y Z ix iy iz =>
    exact ⟨ix h.1 _,iy h.2.1 _,iz h.2.2 _,Or.inl (packs h.1),Or.inr (packs h.2.2)⟩
  | diamond r s t v X Y Z ix iy iz =>
    have e := packs h.2.2.1
    exact ⟨ix h.1 _,iy h.2.1 _,iz h.2.2.1 _,Or.inl (packs h.1),Or.inr e,Or.inr (Or.inr e)⟩

lemma nested_root {P : Shape} (h : P.Nested false) : P.Nested true := by
  cases P <;> simp [Nested] at h ⊢ <;> tauto

lemma values (P : Shape) (d : P.vertices.Nodup) (tree : P.Nested true) :
    Optimal P.graph false false P.ordinary ∧
      (P.Nested false → Exact P.graph P.weight (P.Packed)) := by
  induction P with
  | tip x => exact ⟨tip_opt x,fun _ => tiny x⟩
  | fork r A B ia ib =>
    rw [vertices] at d
    have h := List.nodup_append.mp d
    have a := (ia (List.nodup_append.mp h.1).2.1 (nested_root tree.1)).2 tree.1
    have b := (ib h.2.1 (nested_root tree.2.1)).2 tree.2.1
    have p := couple_fork d
    have use : Uses (Network.fork r A.root B.root)
        ([r] ++ [A.root,B.root]) := by simp [Uses,fork_nodes]
    have q := to_double d a.binary b.binary use p
    obtain ⟨n,o⟩ := q.values p a b tree.2.2
    rw [fork_shape]
    exact ⟨by simpa [ordinary,ports] using o,fun _ => n⟩
  | triangle r s t A B ia ib =>
    rw [vertices] at d
    have h := List.nodup_append.mp d
    have a := (ia (List.nodup_append.mp h.1).2.1 (nested_root tree.1)).2 tree.1
    have b := (ib h.2.1 (nested_root tree.2.1)).2 tree.2.1
    have p := couple_triangle d
    have use : Uses (Network.triangle r s t A.root B.root)
        ([r,s,t] ++ [A.root,B.root]) := by simp [Uses,triangle_nodes]
    have q := to_double d a.binary b.binary use p
    obtain ⟨n,o⟩ := q.values p a b tree.2.2
    rw [triangle_shape]
    exact ⟨by simpa [ordinary,ports] using o,fun _ => n⟩
  | shortcut r s t v A B C ia ib ic =>
    rw [vertices] at d
    have k := List.nodup_append.mp d
    have j := List.nodup_append.mp k.1
    have a := (ia (List.nodup_append.mp j.1).2.1 (nested_root tree.1)).2 tree.1
    have b := (ib j.2.1 (nested_root tree.2.1)).2 tree.2.1
    have c := (ic k.2.1 (nested_root tree.2.2.1)).2 tree.2.2.1
    obtain ⟨σ,f,g,x,q⟩ := shortcut_ren
      (show [r,s,t,v,A.root,B.root,C.root].Nodup from header3 d)
    have p : Table (Network.shortcut r s t v A.root B.root C.root) A.root B.root C.root true := by
      simpa only [f,g,x,q] using J_table.rename σ
    have use : Uses (Network.shortcut r s t v A.root B.root C.root)
        ([r,s,t,v] ++ [A.root,B.root,C.root]) := by simp [Uses,shortcut_nodes]
    have w := to_triple d a.binary b.binary c.binary use p
    obtain ⟨o,n⟩ := w.values p a b c tree.2.2.2
    rw [shortcut_shape]
    refine ⟨by simpa [ordinary,ports,mul_assoc] using o,?_⟩
    intro h
    have e := n (Or.inl rfl)
    exact ⟨e.toSupply,e.lower.weaken (fun z => ⟨⟨z.1,z.2.1⟩,z.2.2,Or.inl rfl⟩)⟩
  | diamond r s t v A B C ia ib ic =>
    rw [vertices] at d
    have k := List.nodup_append.mp d
    have j := List.nodup_append.mp k.1
    have a := (ia (List.nodup_append.mp j.1).2.1 (nested_root tree.1)).2 tree.1
    have b := (ib j.2.1 (nested_root tree.2.1)).2 tree.2.1
    have c := (ic k.2.1 (nested_root tree.2.2.1)).2 tree.2.2.1
    obtain ⟨σ,f,g,x,q⟩ := diamond_ren
      (show [r,s,t,v,A.root,B.root,C.root].Nodup from header3 d)
    have p : Table (Network.diamond r s t v A.root B.root C.root) A.root B.root C.root false := by
      simpa only [f,g,x,q] using D_table.rename σ
    have use : Uses (Network.diamond r s t v A.root B.root C.root)
        ([r,s,t,v] ++ [A.root,B.root,C.root]) := by simp [Uses,diamond_nodes]
    have w := to_triple d a.binary b.binary c.binary use p
    obtain ⟨o,n⟩ := w.values p a b c ⟨tree.2.2.2.1,tree.2.2.2.2.1⟩
    rw [diamond_shape]
    refine ⟨by simpa [ordinary,ports,mul_assoc] using o,?_⟩
    intro h
    have e := n h.2.2.2.2.2
    exact ⟨e.toSupply,e.lower.weaken (fun z => ⟨⟨z.1,z.2.1⟩,z.2.2.1,Or.inr z.2.2.2⟩)⟩

end Shape
end
end BlockCover
