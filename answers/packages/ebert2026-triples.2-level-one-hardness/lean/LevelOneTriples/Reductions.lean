module

public import LevelOneTriples.Tree
public import LevelOneTriples.Encoding

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset


lemma reduced_sub (n : ℕ) (clauses : List Clause) :
    (ReducedInstance n clauses).forbidden ⊆ (levelOneInstance n clauses).forbidden := by
  intro q hq
  simp only [ReducedInstance,levelOneInstance,List.mem_toFinset,List.mem_append,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,anchorForbidden,onArms] at *
  grind

/-- `thm:hard` -/
theorem cactus_reverse (n : ℕ) (clauses : List Clause) (h : Valid n clauses) (G : Network)
    (hg : Rooted G (levelOneInstance n clauses).taxa) (hl : LevelOne G)
    (ha : Agrees G (ReducedInstance n clauses)) : Satisfiable clauses := by
  have ht : (levelOneInstance n clauses).taxa =
      {Taxon.a,Taxon.b,Taxon.bottom,Taxon.sentinel} ∪ others n clauses := by
    simp [levelOneInstance,others]
  have hs : truthLeaves (others n clauses) ⊆ (levelOneInstance n clauses).taxa := by
    rw [ht]
    intro i hi
    simp [truthLeaves] at *
    tauto
  have hf := ha.2
  simp only [ReducedInstance, List.mem_toFinset,List.mem_append,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at hf
  have hb (x : Taxon) (hx : x ∈ others n clauses) :
      ¬ Displays G ⟨.a,.bottom,x⟩ ∧ ¬ Displays G ⟨.bottom,x,.a⟩ := by
    have hm := List.mem_toFinset.mp hx
    exact ⟨hf _ (.inl (.inr ⟨x,hm,.inl rfl⟩)),hf _ (.inl (.inr ⟨x,hm,.inr rfl⟩))⟩
  obtain ⟨c,hc⟩ := anchor_color G _ (others n clauses) hg hl hs (by simp [ht])
    (fun _ hx => ⟨(others_type hx).1,(others_type hx).2.2.2.1⟩)
    (ha.1 _ (by simp [ReducedInstance,anchorRequired]))
    (ha.1 _ (by simp [ReducedInstance,anchorRequired]))
    (hf _ (.inl (.inl rfl))) hb
  exact decode_forbiddens G n clauses h c hc (fun _ hx => hf _ (.inr hx))

lemma ordered_level (n : ℕ) (clauses : List Clause) (h : Valid n clauses) (G : Network)
    (m : ℕ → Bool → Bool) (hm : Encodes (constraints n clauses) m)
    (hr : ∀ q ∈ anchorRequired, Displays G q)
    (hf : ∀ q ∈ anchorForbidden, ¬ Displays G q)
    (ho : ∀ x ∈ others n clauses, ∀ q ∈ onArms x, ¬ Displays G q)
    (hord : Ordered G (others n clauses) (extend m (constraints n clauses))) :
    Agrees G (levelOneInstance n clauses) := by
  constructor
  · exact fun _ hq => hr _ (List.mem_toFinset.mp hq)
  intro q hq
  simp only [levelOneInstance,List.mem_toFinset,List.mem_append,List.mem_flatMap] at hq
  rcases hq with (hq|⟨x,hx,hq⟩)|hq
  · exact hf _ hq
  · exact ho x (List.mem_toFinset.mpr hx) _ hq
  exact ordered_forbiddens G n clauses h m hm hord q hq

lemma level_taxa (n : ℕ) (clauses : List Clause) :
    (levelOneInstance n clauses).taxa =
      {Taxon.a,Taxon.b,Taxon.bottom,Taxon.sentinel} ∪ others n clauses := by
  simp [levelOneInstance,others]

lemma tree_taxa (degree n : ℕ) (clauses : List Clause) :
    (treeInstance degree n clauses).taxa =
      treeAnchors degree ∪ others n clauses := by
  simp [treeInstance,treeAnchors,others,List.toFinset_map,List.toFinset_range]

lemma tree_agree (G : Network) (degree n : ℕ) (clauses : List Clause) :
    Agrees G (treeInstance degree n clauses) ↔
    (∀ x ∈ treeAnchors degree, ∀ y ∈ treeAnchors degree,
        ∀ z ∈ treeAnchors degree ∪ others n clauses, ¬ Displays G ⟨x,y,z⟩) ∧
    (∀ i < degree - 2, ∀ x ∈ others n clauses, ¬ Displays G ⟨.dummy i,x,.a⟩) ∧
    (∀ q ∈ booleanForbiddens (constraints n clauses), ¬ Displays G q) := by
  let L := (List.range (degree-2)).map Taxon.dummy
  let A := [Taxon.a,Taxon.b] ++ L
  let O := booleanTaxa n (constraints n clauses).length
  have hA : A.toFinset = treeAnchors degree := by simp [A,L,treeAnchors,List.toFinset_map,List.toFinset_range]
  have hO : O.toFinset = others n clauses := rfl
  rw [← hA, ← hO, ← List.toFinset_append]
  simp only [Agrees,treeInstance,A,L,O,List.mem_toFinset,Finset.notMem_empty,false_implies,
    implies_true,true_and,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter,
    Bool.and_eq_true,bne_iff_ne,List.mem_range]
  constructor
  · intro h
    refine ⟨?_,?_,fun _ hx => h _ (.inr hx)⟩
    · intro x hx y hy z hz hd
      exact h _ (.inl (.inl ⟨x,hx,y,hy,z,⟨hz,⟨hd.1,Ne.symm hd.2.1⟩,Ne.symm hd.2.2.1⟩,rfl⟩)) hd
    · intro i hi x hx
      exact h _ (.inl (.inr ⟨_,⟨i,hi,rfl⟩,x,hx,rfl⟩))
  · rintro ⟨ha,hb,hf⟩ q ((⟨x,hx,y,hy,z,⟨hz,_⟩,rfl⟩|⟨_,⟨i,hi,rfl⟩,x,hx,rfl⟩)|hq)
    · exact ha _ hx _ hy _ hz
    · exact hb _ hi _ hx
    exact hf _ hq

lemma tree_reverse (degree n : ℕ) (clauses : List Clause)
    (hd : 2 ≤ degree) (h : Valid n clauses) (G : Network)
    (hg : DegreeBoundedTree G (treeInstance degree n clauses).taxa degree)
    (ha : Agrees G (treeInstance degree n clauses)) : Satisfiable clauses := by
  rw [tree_taxa] at hg
  obtain ⟨h₁,h₂,h₃⟩ := (tree_agree G degree n clauses).mp ha
  obtain ⟨c,hc⟩ := tree_color G degree hd _ hg (fun _ hx => (others_type hx).2.2.2.2) h₁ h₂
  exact decode_forbiddens G n clauses h c hc h₃

end LevelOneTriples
