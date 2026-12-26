module

public import LevelOneTriples.WPaths

@[expose] public noncomputable section

namespace LevelOneTriples.Witness.Frame
open Finset N

variable (F : Frame)

def labels (O : Finset Taxon) : Finset Taxon :=
  ({Taxon.a,Taxon.b} ∪ O) ∪
    (if F.net then {Taxon.sentinel,Taxon.bottom} else ∅) ∪
    (range F.extra).image Taxon.dummy

lemma label_iff {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c)
    (x : Taxon) : Vertex.leaf x ∈ F.graph.vertices ↔ x ∈ F.labels O := by
  have hiff : x ∈ F.labels O ↔ (∃ b i, i ≤ F.last b ∧ F.name b i = x) ∨
      (F.net = true ∧ (x = Taxon.sentinel ∨ x = Taxon.bottom)) ∨
      ∃ j < F.extra, Taxon.dummy j = x := by
    simp only [labels,mem_union,h.exactSet,mem_image,mem_range]
    cases hnet : F.net <;> simp [or_assoc]
  rw [hiff]
  constructor
  · intro hx
    obtain ⟨u,hu,he⟩ := F.unpack hx
    cases u <;> simp [code,valid] at hu he
    · rename_i b i
      exact .inl ⟨b,i,hu,he⟩
    · exact .inr (.inl ⟨hu,.inl he.symm⟩)
    · exact .inr (.inl ⟨hu,.inr he.symm⟩)
    · exact .inr (.inr ⟨_,hu,he⟩)
  rintro (⟨b,i,hi,rfl⟩|⟨hn,rfl|rfl⟩|⟨j,hj,rfl⟩)
  · exact F.code_mem (v := tip b i) hi
  · exact F.code_mem (v := sent) hn
  · exact F.code_mem (v := bot) hn
  · exact F.code_mem (v := pad j) hj

variable {F} (hs : F.Sound)
include hs

lemma indeg {v : N} (hv : F.valid v) : F.graph.indeg (F.code v) =
    if v = root then 0 else if v = hub then 2 else 1 := by
  rw [in_degree hs hv, in_count]

lemma outdeg {v : N} (hv : F.valid v) : F.graph.outdeg (F.code v) =
    match v with
    | root => if F.net then 2 else F.extra+2
    | bridge | fork _ | stem _ _ => 2
    | hub => 1
    | _ => 0 := by
  rw [out_degree hs hv,out_count]
  cases v <;> rfl

omit hs in
lemma rooted {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c) :
    Rooted F.graph (F.labels O) := by
  have hs : F.Sound := ⟨O,c,h⟩
  refine ⟨F.code_mem (v := root) trivial, (indeg hs (v := root) trivial).trans ?_,?_,?_,
    F.label_iff h,?_,?_,?_⟩
  · rfl
  · intro a b ha
    obtain ⟨u,v,hu,e,rfl,rfl⟩ := F.unpackArc ha
    exact ⟨F.code_mem hu,F.code_mem (F.out_valid hu e),no_backtrack hs hu e⟩
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := F.unpack ha
    exact F.from_root hu
  · intro x hx
    obtain ⟨u,hu,he⟩ := F.unpack ((F.label_iff h x).mpr hx)
    rw [← he,outdeg hs hu]
    cases u <;> simp [code] at he ⊢
  · intro i hi
    obtain ⟨u,hu,he⟩ := F.unpack hi
    rw [← he,outdeg hs hu]
    cases u <;> simp [code] at he ⊢
    split <;> omega
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := F.unpack ha
    rw [indeg hs hu,outdeg hs hu]
    cases u <;> simp
    split <;> omega

lemma is_hybrid {u : Vertex} (hr : Reticulation F.graph u) : u = F.code hub := by
  obtain ⟨u,hu,rfl⟩ := F.unpack hr.1
  have hi := hr.2
  rw [indeg hs hu] at hi
  split_ifs at hi with _ hh <;> first | omega | rw [hh]

omit hs in
lemma binary {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c)
    (hn : F.net = true) : Binary F.graph (F.labels O) := by
  have hs : F.Sound := ⟨O,c,h⟩
  refine ⟨⟨rooted h,?_⟩,?_⟩
  · intro u hr
    rw [is_hybrid hs hr]
    exact ⟨indeg hs (v := hub) hn,outdeg hs (v := hub) hn⟩
  intro a ha
  obtain ⟨u,hu,rfl⟩ := F.unpack ha
  rw [indeg hs hu,outdeg hs hu]
  cases u <;> simp [hn]

lemma unique_hybrid (hn : F.net = true) : OneReticulation F.graph := by
  refine ⟨F.code hub,⟨F.code_mem (v := hub) hn,?_⟩,fun _ hr => is_hybrid hs hr⟩
  rw [indeg hs (v := hub) hn]
  decide

lemma normal (hn : F.net = true) : Normal F.graph := by
  constructor
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := F.unpack hx
    rw [outdeg hs hu]
    intro ho
    suffices ∃ v, v ∈ F.out u ∧ v ≠ root ∧ v ≠ hub by
      obtain ⟨v,hv,h₁,h₂⟩ := this
      refine ⟨F.code v,F.arcs hu hv,?_⟩
      rw [indeg hs (F.out_valid hu hv),ite_eq_right h₁,ite_eq_right h₂]
    cases u <;> simp only [out] <;> try exact (Nat.lt_irrefl 0 ho).elim
    · exact ⟨bridge,by simp [hn]⟩
    · exact ⟨sent,by simp⟩
    · rename_i b
      exact ⟨stem b 0,by simp⟩
    · exact ⟨bot,by simp⟩
    · rename_i b i
      exact ⟨tip b i,by simp⟩
  · rintro x y h ⟨z,hz,ne,hr⟩
    obtain ⟨u,v,hu,he,rfl,rfl⟩ := F.unpackArc h
    obtain ⟨w,hw,rfl⟩ := from_code hs hu hz
    exact shortcuts hs hu he hw ne hr

omit hs in
lemma tree {O : Finset Taxon} {c : Taxon → Bool} (h : Arranged F.toOrderData O c)
    (hn : F.net = false) :
    DegreeBoundedTree F.graph (F.labels O) (F.extra+2) := by
  have hs : F.Sound := ⟨O,c,h⟩
  refine ⟨rooted h,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := F.unpack hx
  rw [indeg hs hu,outdeg hs hu]
  cases u <;> simp [valid,hn] at hu ⊢

end LevelOneTriples.Witness.Frame
