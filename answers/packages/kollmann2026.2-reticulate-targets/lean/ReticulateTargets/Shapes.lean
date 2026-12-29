module

public import ReticulateTargets.PairSchedule

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network
namespace Shape
variable {A B C : Shape} {G : Network} {v w : ℕ} {L R : List ℕ}

lemma root_on (P : Shape) : P.root ∈ P.vertices := by cases P <;> simp [root,vertices]

lemma one_root (P : Shape) : [P.root].Sublist P.vertices :=
  List.singleton_sublist.mpr P.root_on

lemma endpoints (P : Shape) (e : (v,w) ∈ P.edges) :
    v ∈ P.vertices ∧ w ∈ P.vertices := by
  induction P with
  | tip => simp [edges] at e
  | fork r A B ia ib =>
    have := A.root_on
    have := B.root_on
    simp only [edges,vertices,mem_union,mem_insert,mem_singleton,Prod.mk.injEq,
      List.mem_append,List.mem_singleton] at e ⊢
    grind
  | triangle r s h A B ia ib =>
    have := A.root_on
    have := B.root_on
    simp only [edges,vertices,mem_union,mem_insert,mem_singleton,Prod.mk.injEq,
      List.mem_append,List.mem_cons,List.not_mem_nil] at e ⊢
    grind
  | shortcut r s t h A B C ia ib ic | diamond r s t h A B C ia ib ic =>
    have := A.root_on
    have := B.root_on
    have := C.root_on
    simp only [edges,vertices,mem_union,mem_insert,mem_singleton,Prod.mk.injEq,
      List.mem_append,List.mem_cons,List.not_mem_nil] at e ⊢
    grind

lemma on_list (P : Shape) (h : v ∈ P.graph.nodes) : v ∈ P.vertices := by
  rcases mem_nodes.mp h with rfl|⟨_,e⟩|⟨_,e⟩
  · exact P.root_on
  · exact (P.endpoints e).1
  exact (P.endpoints e).2

lemma header (h : (L ++ A.vertices ++ B.vertices).Nodup) :
    (L ++ [A.root,B.root]).Nodup := by
  simpa using (((List.Sublist.refl L).append A.one_root).append B.one_root).nodup h

lemma header3 (h : (L ++ A.vertices ++ B.vertices ++ C.vertices).Nodup) :
    (L ++ [A.root,B.root,C.root]).Nodup := by
  simpa using ((((List.Sublist.refl L).append A.one_root).append B.one_root).append
    C.one_root).nodup h

def Uses (G : Network) (L : List ℕ) : Prop := ∀ v ∈ G.nodes, v ∈ L

lemma graft (h : (L ++ A.vertices ++ R).Nodup)
    (u : Uses G (L ++ A.root::R)) (m : A.root ∈ G.leaves) :
    G.Link A.root A.graph := by
  obtain ⟨n,_,f⟩ := List.nodup_append.mp h
  obtain ⟨_,_,q⟩ := List.nodup_append.mp n
  refine ⟨m,?_⟩
  intro v hv ha
  have i := A.on_list ha
  have j := u v hv
  rw [List.mem_append,List.mem_cons] at j
  rcases j with k|k|k
  · exact (q v k v i rfl).elim
  · exact k
  exact (f v (List.mem_append.mpr (Or.inr i)) v k rfl).elim

lemma uses_next (l : G.Link A.root A.graph) (u : Uses G (L ++ A.root::R)) :
    Uses (G.fill A.root A.graph) (L ++ A.vertices ++ R) := by
  intro v hv
  rw [l.nodes,mem_union,mem_erase] at hv
  simp only [List.mem_append]
  rcases hv with ⟨n,k⟩|k
  · have f := u v k
    rw [List.mem_append,List.mem_cons] at f
    exact f.imp (fun z => Or.inl z) (fun z => z.resolve_left n)
  exact Or.inl (Or.inr (A.on_list k))

lemma to_double {c : Bool} (h : (L ++ A.vertices ++ B.vertices).Nodup)
    (a : A.graph.Binary) (b : B.graph.Binary) (u : Uses G (L ++ [A.root,B.root]))
    (p : Couple G A.root B.root c) : Double G A.root A.graph B.root B.graph := by
  have h' : (L ++ A.vertices ++ [B.root]).Nodup :=
    ((List.Sublist.refl _).append B.one_root).nodup h
  have f := graft h' u p.x_in
  have z := uses_next f u
  have k := graft (A := B) (R := []) (L := L ++ A.vertices) (by simpa using h)
    z (f.next_leaf p.ne.symm p.y_in)
  exact ⟨p.binary,a,b,p.ne,p.y_in,f,k⟩

lemma couple_fork {r : ℕ} (h : ([r] ++ A.vertices ++ B.vertices).Nodup) :
    Couple (Network.fork r A.root B.root) A.root B.root false := by
  obtain ⟨σ,i,j,k⟩ := fork_ren (show [r,A.root,B.root].Nodup from header h)
  simpa only [i,j,k] using F_couple.rename σ

lemma couple_triangle {r s t : ℕ} (h : ([r,s,t] ++ A.vertices ++ B.vertices).Nodup) :
    Couple (Network.triangle r s t A.root B.root) A.root B.root true := by
  obtain ⟨σ,i,j,k⟩ := triangle_ren (show [r,s,t,A.root,B.root].Nodup from header h)
  simpa only [i,j,k] using C_couple.rename σ

lemma fork_shape (r : ℕ) (A B : Shape) :
    (Shape.fork r A B).graph =
      double (Network.fork r A.root B.root) A.root A.graph B.root B.graph := by
  change _ = ((Network.fork r A.root B.root).fill A.graph.root A.graph).fill
    B.graph.root B.graph
  rw [fill_self_root,fill_self_root]
  rfl

lemma triangle_shape (r s t : ℕ) (A B : Shape) :
    (Shape.triangle r s t A B).graph =
      double (Network.triangle r s t A.root B.root) A.root A.graph B.root B.graph := by
  change _ = ((Network.triangle r s t A.root B.root).fill A.graph.root A.graph).fill
    B.graph.root B.graph
  rw [fill_self_root,fill_self_root]
  rfl
end Shape

end
end ReticulateTargets
