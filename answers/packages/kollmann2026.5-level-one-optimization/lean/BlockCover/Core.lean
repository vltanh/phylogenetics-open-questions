module

public import BlockCover.Project

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Network

variable {x s t r a b z : ℕ}

def shortcut (x s t r a b z : ℕ) : Network :=
  ⟨x,{(x,r),(x,s),(s,t),(t,r),(s,a),(t,b),(r,z)}⟩

def J := shortcut 0 1 2 3 4 5 6

lemma shortcut_nodes : (shortcut x s t r a b z).nodes = {x,s,t,r,a,b,z} := by
  ext;simp [shortcut,nodes];tauto

lemma shortcut_ren (h : [x,s,t,r,a,b,z].Nodup) :
    ∃ σ : Perm, σ 4 = a ∧ σ 5 = b ∧ σ 6 = z ∧
      J.ren σ = shortcut x s t r a b z := by
  obtain ⟨σ,p⟩ := perm_list _ h
  have h₀ := p 0 (by simp)
  have h₁ := p 1 (by simp)
  have h₂ := p 2 (by simp)
  have h₃ := p 3 (by simp)
  have h₄ := p 4 (by simp)
  have h₅ := p 5 (by simp)
  have h₆ := p 6 (by simp)
  simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨_,h₄,h₅,h₆,by simp [J,shortcut,ren,act,h₀,h₁,h₂,h₃,h₄,h₅,h₆]⟩

lemma J_binary : J.Binary := by apply forward_binary <;> decide +kernel
lemma J_labels : J.leaves = {4,5,6} := by decide +kernel

end Network
namespace Shape

def frame : Shape → List ℕ
  | .tip x => [x]
  | .fork r .. => [r]
  | .triangle r s v .. => [r,s,v]
  | .shortcut r s t v .. | .diamond r s t v .. => [r,s,t,v]

def core (P : Shape) := (P.contract root).graph

variable {P : Shape}

lemma partition (P : Shape) : P.vertices = P.frame ++ P.ports.flatMap vertices := by
  cases P <;> simp [vertices,frame,ports]

lemma header_nd (h : P.vertices.Nodup) :
    (P.frame ++ P.ports.map root).Nodup := by
  rw [partition] at h
  have sub (L : List Shape) : (L.map root).Sublist (L.flatMap vertices) := by
    induction L with
    | nil => simp
    | cons X L ih => exact X.one_root.append ih
  exact ((List.Sublist.refl _).append (sub _)).nodup h

lemma core_good (h : P.vertices.Nodup) :
    P.core.Binary ∧ (∀ X ∈ P.ports, X.root ∈ P.core.leaves) ∧
      Uses P.core (P.frame ++ P.ports.map root) ∧ (∀ v ∈ P.frame, v ∈ P.core.nodes) := by
  have k := header_nd h
  cases P with
  | tip x =>
    change (Network.tip x).Binary ∧ (∀ X ∈ ([] : List Shape), X.root ∈ (Network.tip x).leaves) ∧
      Uses (Network.tip x) [x] ∧ ∀ v ∈ [x], v ∈ (Network.tip x).nodes
    simp [Uses,tip_binary]
  | fork r A B =>
    obtain ⟨σ,a,b,z⟩ := fork_ren (show [r,A.root,B.root].Nodup from k)
    have e : (Shape.fork r A B).core = Network.fork r A.root B.root := by
      simp [core,contract,graph,edges,root,Network.fork]
    rw [e]
    have l : (Network.fork r A.root B.root).leaves = {A.root,B.root} := by
      rw [← z,ren_leaves,F_labels];simp [a,b]
    exact ⟨z ▸ F_binary.ren σ,by simp [ports,l],by simp [Uses,fork_nodes,frame,ports],
      by simp [frame,fork_nodes]⟩
  | triangle r s v A B =>
    obtain ⟨σ,a,b,z⟩ := triangle_ren (show [r,s,v,A.root,B.root].Nodup from k)
    have e : (Shape.triangle r s v A B).core = Network.triangle r s v A.root B.root := by
      simp [core,contract,graph,edges,root,Network.triangle]
    rw [e]
    have l : (Network.triangle r s v A.root B.root).leaves = {A.root,B.root} := by
      rw [← z,ren_leaves,C_labels];simp [a,b]
    exact ⟨z ▸ C_binary.ren σ,by simp [ports,l],by simp [Uses,triangle_nodes,frame,ports],
      by simp [frame,triangle_nodes]⟩
  | diamond r s t v A B H =>
    obtain ⟨σ,a,b,j,z⟩ := diamond_ren (show [r,s,t,v,A.root,B.root,H.root].Nodup from k)
    have e : (Shape.diamond r s t v A B H).core =
        Network.diamond r s t v A.root B.root H.root := by
      simp [core,contract,graph,edges,root,Network.diamond]
    rw [e]
    have l : (Network.diamond r s t v A.root B.root H.root).leaves =
        {A.root,B.root,H.root} := by
      rw [← z,ren_leaves,D_labels];simp [a,b,j]
    exact ⟨z ▸ D_binary.ren σ,by simp [ports,l],by simp [Uses,diamond_nodes,frame,ports],
      by simp [frame,diamond_nodes]⟩
  | shortcut r s t v A B H =>
    obtain ⟨σ,a,b,j,z⟩ := shortcut_ren (show [r,s,t,v,A.root,B.root,H.root].Nodup from k)
    have e : (Shape.shortcut r s t v A B H).core =
        Network.shortcut r s t v A.root B.root H.root := by
      simp [core,contract,graph,edges,root,Network.shortcut]
    rw [e]
    have l : (Network.shortcut r s t v A.root B.root H.root).leaves =
        {A.root,B.root,H.root} := by
      rw [← z,ren_leaves,J_labels];simp [a,b,j]
    exact ⟨z ▸ J_binary.ren σ,by simp [ports,l],by simp [Uses,shortcut_nodes,frame,ports],
      by simp [frame,shortcut_nodes]⟩

lemma expanded (P : Shape) : expand P.core P.ports = P.graph := by
  have eq (B : Network) (A : Shape) : B.fill A.root A.graph =
      ⟨B.root,B.arcs ∪ A.edges⟩ := fill_self_root B A.graph
  cases P <;> simp only [ports,expand,eq] <;>
    simp [core,contract,graph,edges,root,union_assoc,union_comm]

end Shape
end
end BlockCover
