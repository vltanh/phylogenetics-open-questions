module

public import BlockCover.Core

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Shape

variable {P : Shape} {S : List Pair} {T : Network}

lemma socket_step (h : P.vertices.Nodup)
    (u : ∀ Q ∈ P.ports, Q.graph.Binary) : Sockets P.core P.ports := by
  obtain ⟨a,b,c,_⟩ := core_good h
  rw [partition] at h
  obtain ⟨_,k,f⟩ := List.nodup_append.mp h
  have sep : P.ports.Pairwise (fun X Y => Disjoint X.graph.nodes Y.graph.nodes) := by
    apply (List.nodup_flatMap.mp k).2.imp
    intro X Y d
    exact disjoint_left.mpr (fun x g j =>
      (List.disjoint_iff_ne.mp d x (X.on_list g) x (Y.on_list j)) rfl)
  refine ⟨a,u,?_,sep⟩
  intro Q q
  refine ⟨b Q q,?_⟩
  intro v m n
  rcases List.mem_append.mp (c v m) with i|i
  · exact (f v i v (List.mem_flatMap.mpr ⟨Q,q,Q.on_list n⟩) rfl).elim
  obtain ⟨A,z,rfl⟩ := List.mem_map.mp i
  by_cases e : Q = A
  · rw [e]
  have sym : Std.Symm (fun X Y : Shape => Disjoint X.graph.nodes Y.graph.nodes) :=
    ⟨fun _ _ j => j.symm⟩
  exact (disjoint_left.mp (sep.forall q z e) n (root_mem A.graph)).elim

lemma sockets (h : P.vertices.Nodup) : Sockets P.core P.ports := by
  induction P with
  | tip => exact socket_step h (by simp [ports])
  | fork r X Y ia ib | triangle r s t X Y ia ib =>
    apply socket_step h
    rw [vertices] at h
    have b := List.nodup_append.mp h
    have a := List.nodup_append.mp b.1
    have x := (ia a.2.1).well.1
    have y := (ib b.2.1).well.1
    rw [expanded] at x y
    simp [ports,x,y]
  | diamond r s t v X Y Z ia ib ic | shortcut r s t v X Y Z ia ib ic =>
    apply socket_step h
    rw [vertices] at h
    have c := List.nodup_append.mp h
    have b := List.nodup_append.mp c.1
    have a := List.nodup_append.mp b.1
    have x := (ia a.2.1).well.1
    have y := (ib b.2.1).well.1
    have z := (ic c.2.1).well.1
    rw [expanded] at x y z
    simp [ports,x,y,z]

lemma binary (h : P.vertices.Nodup) : P.graph.Binary := by
  simpa only [expanded] using (sockets h).well.1

lemma contracted {σ : Perm} {f : Shape → ℕ}
    (a : ∀ X ∈ P.ports, σ X.root = f X)
    (b : ∀ x ∈ P.frame, σ x = x) : P.core.ren σ = (P.contract f).graph := by
  cases P <;> simp only [ports,frame,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff] at a b <;> simp_all [core,contract,graph,edges,root,ren,act]

lemma project (h : P.vertices.Nodup) (m : MinimalReduction P.graph S) (t : T.Tree) :
    (∀ Q ∈ P.ports, MinimalReduction Q.graph (Q.internalProjection S)) ∧
    MinimalReduction (P.contract (representative S)).graph (P.blockProjection S) ∧
    (T.reduce ((P.ports.flatMap fun Q => Q.internalProjection S) ++
      P.blockProjection S)).leaves = (T.reduce S).leaves := by
  obtain ⟨i,e,σ,d,g,k⟩ := (sockets h).actions (S := S) (by rwa [expanded])
  have f (v) (u : v ∈ P.frame) : σ v = v :=
    g v ((core_good h).2.2.2 v u) (fun X j =>
      (List.nodup_append.mp (header_nd h)).2.2 v u _ (List.mem_map.mpr ⟨X,j,rfl⟩))
  rw [contracted d f] at k
  exact ⟨i,k,e T t⟩

end Shape
end
end BlockCover
