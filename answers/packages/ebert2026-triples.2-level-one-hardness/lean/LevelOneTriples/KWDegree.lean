module

public import LevelOneTriples.KWGraph

@[expose] public noncomputable section

namespace LevelOneTriples.KW.Frame
open Finset Witness N

variable (F : Frame)

set_option maxHeartbeats 3500000 in
lemma dual {u v : N} (hu : F.valid u) (hv : F.valid v) :
    v ∈ F.out u ↔ u ∈ F.inp v := by
  have hk := F.hk
  cases v with
  | stem b j =>
    cases j <;> cases u <;> simp [valid,inp,out] at hu hv ⊢
    all_goals split_ifs <;> simp_all <;> grind
  | _ =>
    cases u <;> simp [valid,inp,out] at hu hv ⊢
    all_goals try split_ifs
    all_goals grind

lemma code_mem {v : N} (h : F.valid v) : F.code v ∈ F.graph.vertices :=
  mem_image.mpr ⟨v,(F.nodes_iff _).mpr h,rfl⟩

lemma unpack {a : Vertex} (ha : a ∈ F.graph.vertices) :
    ∃ v, F.valid v ∧ F.code v = a := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  exact ⟨v,(F.nodes_iff _).mp hv,rfl⟩

lemma arcs {u v : N} (hu : F.valid u) (h : v ∈ F.out u) :
    Arc F.graph (F.code u) (F.code v) :=
  mem_biUnion.mpr ⟨u,(F.nodes_iff _).mpr hu,mem_image.mpr ⟨v,h,rfl⟩⟩

lemma unpackArc {a b : Vertex} (h : Arc F.graph a b) :
    ∃ u v, F.valid u ∧ v ∈ F.out u ∧ F.code u = a ∧ F.code v = b := by
  obtain ⟨u,hu,h⟩ := mem_biUnion.mp h
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  exact ⟨u,v,(F.nodes_iff _).mp hu,hv,Prod.mk.inj he⟩

variable {F} (hs : F.Sound)
include hs

lemma from_code {u : N} (hu : F.valid u) {b : Vertex} (h : Arc F.graph (F.code u) b) :
    ∃ v, v ∈ F.out u ∧ F.code v = b := by
  obtain ⟨u',v,hu',hv,he,rfl⟩ := F.unpackArc h
  obtain rfl := F.inj hs hu' hu he
  exact ⟨v,hv,rfl⟩

lemma out_degree {u : N} (hu : F.valid u) : F.graph.outdeg (F.code u) = (F.out u).card := by
  unfold Network.outdeg
  have eq : F.graph.arcs.filter (fun a => a.1 = F.code u) =
      (F.out u).image (fun v => (F.code u,F.code v)) := by
    ext ⟨a,b⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,rfl⟩
      obtain ⟨v,hv,rfl⟩ := from_code hs hu h
      exact ⟨v,hv,rfl⟩
    · rintro ⟨v,hv,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨F.arcs hu hv,rfl⟩
  rw [eq,card_image_iff]
  exact fun _ hx _ hy he => F.inj hs (F.out_valid hu hx) (F.out_valid hu hy) (Prod.mk.inj he).2

lemma in_degree {v : N} (hv : F.valid v) : F.graph.indeg (F.code v) = (F.inp v).card := by
  unfold Network.indeg
  have eq : F.graph.arcs.filter (fun a => a.2 = F.code v) =
      (F.inp v).image (fun u => (F.code u,F.code v)) := by
    ext ⟨a,b⟩
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨h,rfl⟩
      obtain ⟨u,v',hu,hh,rfl,he⟩ := F.unpackArc h
      obtain rfl := F.inj hs (F.out_valid hu hh) hv he
      exact ⟨u,(F.dual hu hv).mp hh,rfl⟩
    · rintro ⟨u,hu,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hp := F.inp_valid hv hu
      exact ⟨F.arcs hp ((F.dual hp hv).mpr hu),rfl⟩
  rw [eq,card_image_iff]
  exact fun _ hx _ hy he => F.inj hs (F.inp_valid hv hx) (F.inp_valid hv hy) (Prod.mk.inj he).1

def indegree : N → ℕ
  | root => 0
  | hub _ => 2
  | _ => 1

def outdegree : N → ℕ
  | root | bridge | lane _ _ | fork _ _ | stem _ _ => 2
  | hub _ => 1
  | _ => 0

omit hs in
lemma in_count (v : N) : (F.inp v).card = indegree v := by
  cases v with
  | stem b i => cases i <;> simp [inp,indegree]
  | _ => simp [inp,indegree]

omit hs in
lemma out_count (u : N) (hu : F.valid u) : (F.out u).card = outdegree u := by
  cases u <;> simp [out,outdegree,valid] at hu ⊢
  all_goals split_ifs <;> simp_all

end LevelOneTriples.KW.Frame
