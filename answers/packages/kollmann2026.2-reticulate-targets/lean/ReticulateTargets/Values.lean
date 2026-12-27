module

public import ReticulateTargets.GridPacks

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network
namespace Shape
variable {A B C : Shape} {G : Network} {L : List ℕ}

lemma to_triple (h : (L ++ A.vertices ++ B.vertices ++ C.vertices).Nodup)
    (a : A.graph.Binary) (b : B.graph.Binary) (c : C.graph.Binary)
    (u : Uses G (L ++ [A.root,B.root,C.root]))
    (p : Table G A.root B.root C.root) :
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

lemma portfolios (P : Shape) (d : P.vertices.Nodup) (tree : P.Short) :
    Portfolio P.graph P.survivalCost ∧ Optimal P.graph false false P.ordinaryCost := by
  induction P with
  | tip x => exact ⟨tip_port x,tip_opt x⟩
  | fork r A B ia ib =>
    rw [vertices] at d
    have h := List.nodup_append.mp d
    have a := (ia (List.nodup_append.mp h.1).2.1 tree.1).1
    have b := (ib h.2.1 tree.2).1
    have p := couple_fork d
    have use : Uses (Network.fork r A.root B.root) ([r] ++ [A.root,B.root]) := by
      simp [Uses,fork_nodes]
    have k := to_double d a.binary b.binary use p
    rw [fork_shape]
    exact ⟨fork_port k p a b,k.ordinary p a b⟩
  | triangle r s t A B ia ib =>
    rw [vertices] at d
    have h := List.nodup_append.mp d
    have a := (ia (List.nodup_append.mp h.1).2.1 tree.1).1
    have b := (ib h.2.1 tree.2).1
    have p := couple_triangle d
    have use : Uses (Network.triangle r s t A.root B.root)
        ([r,s,t] ++ [A.root,B.root]) := by simp [Uses,triangle_nodes]
    have k := to_double d a.binary b.binary use p
    rw [triangle_shape]
    exact ⟨triangle_port k p a b,k.ordinary p a b⟩
  | shortcut => contradiction
  | diamond r s t v A B C ia ib ic =>
    rw [vertices] at d
    have k := List.nodup_append.mp d
    have l := List.nodup_append.mp k.1
    have a := (ia (List.nodup_append.mp l.1).2.1 tree.1).1
    have b := (ib l.2.1 tree.2.1).1
    have c := (ic k.2.1 tree.2.2).1
    obtain ⟨σ,i,j,x,q⟩ := diamond_ren
      (show [r,s,t,v,A.root,B.root,C.root].Nodup from header3 d)
    have p : Table (Network.diamond r s t v A.root B.root C.root) A.root B.root C.root := by
      simpa only [i,j,x,q] using D_table.rename σ
    have use : Uses (Network.diamond r s t v A.root B.root C.root)
        ([r,s,t,v] ++ [A.root,B.root,C.root]) := by simp [Uses,diamond_nodes]
    rw [diamond_shape]
    have q := to_triple d a.binary b.binary c.binary use p
    exact ⟨q.survival p a b c,q.grid p a b c⟩


lemma triangles (P : Shape) (h : P.OnlyTriangles) :
    P.Short ∧ P.survivalCost = P.weight ∧ P.ordinaryCost = P.subnetworkValue := by
  induction P with
  | tip => simp [Short,survivalCost,ordinaryCost,subnetworkValue,ports,weight]
  | fork r A B ia ib | triangle r s t A B ia ib =>
    obtain ⟨sa,ea,_⟩ := ia h.1
    obtain ⟨sb,eb,_⟩ := ib h.2
    simp [Short,survivalCost,ordinaryCost,subnetworkValue,ports,weight,sa,sb,ea,eb]
  | shortcut => contradiction
  | diamond => contradiction

lemma costs (P : Shape) (h : P.ValueDomain) : P.Short ∧ P.ordinaryCost = P.subnetworkValue := by
  rcases h with p|p
  · have t := P.triangles p;exact ⟨t.1,t.2.2⟩
  cases P with
  | diamond r s t v A B C =>
    obtain ⟨sa,ea,_⟩ := A.triangles p.1
    obtain ⟨sb,eb,_⟩ := B.triangles p.2.1
    obtain ⟨sc,ec,_⟩ := C.triangles p.2.2
    simp [Short,ordinaryCost,subnetworkValue,sa,sb,sc,ea,eb,ec]
  | _ => contradiction

end Shape

namespace Proof

/-- Ordinary and survival optima of recursively nested blocks (`thm:value`). -/
theorem short_shape_values (P : Shape) (hids : P.vertices.Nodup) (hP : P.Short) :
    Optimal P.graph true false P.survivalCost ∧ Optimal P.graph false false P.ordinaryCost := by
  obtain ⟨a,b⟩ := P.portfolios hids hP
  exact ⟨a.optimal,b⟩

/-- Survival formula for forks and triangles (`thm:value`). -/
theorem survival_fork_triangle (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.OnlyTriangles) : Optimal P.graph true false P.weight := by
  obtain ⟨s,a,_⟩ := P.triangles hP
  rw [← a]
  exact (short_shape_values P hids s).1

/-- Ordinary formula with an optional root diamond (`thm:value`). -/
theorem exact_subnetwork_cover_value (P : Shape) (hids : P.vertices.Nodup)
    (hP : P.ValueDomain) : Optimal P.graph false false P.subnetworkValue := by
  obtain ⟨s,a⟩ := P.costs hP
  rw [← a]
  exact (short_shape_values P hids s).2

end Proof

end
end ReticulateTargets
