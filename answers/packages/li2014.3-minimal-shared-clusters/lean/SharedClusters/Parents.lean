module

public import SharedClusters.Ports

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open Relation
open scoped Classical

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {C E D : Finset X}

theorem accessibility_criterion (hc : C ∈ H) (hd : D ∈ H) (hn : D.Nonempty) :
    accessible H C D ↔ D = C ∨ D ⊂ enclosure H C := by
  constructor
  · intro h
    by_cases h' : Soft H C
    · have hs := (in_enclosure hd).trans (enclosure_mono h)
      rw [(soft_iff_enclosure hc).mp h'] at hs
      by_cases he : C ⊆ D
      · exact Or.inl (subset_antisymm hs he)
      · exact Or.inr (by rw [(soft_iff_enclosure hc).mp h']; exact ⟨hs,he⟩)
    · exact Or.inr (accessible_strict ((band_iff hc).mpr h') h)
  · rintro (rfl|hs)
    · exact .refl
    · exact proper_accessible hc hd hn hs

theorem ancestors_comparable (hc : C ∈ H) (he : E ∈ H) (hn : ∀ B ∈ H, B.Nonempty)
    (h : accessible H C D) (h' : accessible H E D) :
    accessible H C E ∨ accessible H E C := by
  obtain ⟨x,hx⟩ := hn D (reaches_hard hc h)
  have hxC := mem_enclosure.mpr ⟨D,reaches_hard hc h,h,hx⟩
  have hxE := mem_enclosure.mpr ⟨D,reaches_hard hc h,h',hx⟩
  have aux {B A : Finset X} (hb : B ∈ H) (ha : A ∈ H)
      (hs : enclosure H B ⊆ enclosure H A) : accessible H A B ∨ accessible H B A := by
    have hs' := (in_enclosure hb).trans hs
    by_cases hsub : enclosure H A ⊆ B
    · exact Or.inr (.single ⟨hb,ha,Or.inl ((in_enclosure ha).trans hsub)⟩)
    · exact Or.inl (proper_accessible ha hb (hn B hb) ⟨hs',hsub⟩)
  rcases (enclosure_strong he).2 _ (enclosure_soft hc) with hs|hs|hs
  · exact aux he hc hs
  · exact (aux hc he hs).symm
  · exact False.elim (disjoint_left.mp hs hxE hxC)

variable [Fintype X] {F : Finset (Finset (Finset X))}

theorem forest_nonempty (hf : Forest F) : ∀ C ∈ F.biUnion id, C.Nonempty := by
  intro C hc
  obtain ⟨T,_,h⟩ := clade_occurrence hf hc
  exact T.nonempty _ h

theorem last_entry (hf : Forest F) (h : accessible (F.biUnion id) C D)
    (hn : ¬ accessible (F.biUnion id) D C) :
    ∃ A B, Arc F A B ∧ accessible (F.biUnion id) C A ∧
      accessible (F.biUnion id) B D ∧ accessible (F.biUnion id) D B ∧
      ¬ accessible (F.biUnion id) D A := by
  have hp := (compact_reachability hf).mpr h
  clear h
  induction hp with
  | refl => exact False.elim (hn .refl)
  | @tail A B hp e ih =>
    by_cases h' : accessible (F.biUnion id) B A
    · obtain ⟨R,S,hr,hs,ht,hu,hv⟩ := ih (fun h => hn (h'.trans h))
      exact ⟨R,S,hr,hs,ht.tail (arc_forces e),h'.trans hu,fun h =>
        hv (ReflTransGen.head (arc_forces e) h)⟩
    · exact ⟨A,B,e,(compact_reachability hf).mp hp,.refl,.refl,h'⟩

theorem component_parent (hf : Forest F) (rank : Finset X → ℕ)
    (horder : ∀ A B, accessible (F.biUnion id) A B → ¬ accessible (F.biUnion id) B A →
      rank B < rank A)
    {S : Finset X} (he : Arc F E S) (hs : accessible (F.biUnion id) S D)
    (hm : ∀ A B, Arc F A B → accessible (F.biUnion id) B D →
      accessible (F.biUnion id) D B → ¬ accessible (F.biUnion id) D A → rank E ≤ rank A)
    (h : accessible (F.biUnion id) C D) (hn : ¬ accessible (F.biUnion id) D C) :
    accessible (F.biUnion id) C E := by
  obtain ⟨A,B,ha,hc,hb,hd,hn'⟩ := last_entry hf h hn
  have had := ReflTransGen.head (arc_forces ha) hb
  have hed := ReflTransGen.head (arc_forces he) hs
  have hle := hm A B ha hb hd hn'
  apply hc.trans
  by_contra h'
  have h'' := (ancestors_comparable (arc_forces ha).1 (arc_forces he).1
    (forest_nonempty hf) had hed).resolve_left h'
  exact not_lt.mpr hle (horder E A h'' h')

end

end SharedClusters
