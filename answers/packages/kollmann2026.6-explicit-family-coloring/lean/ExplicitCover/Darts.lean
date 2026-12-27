module

public import ExplicitCover.Middle
public import ExplicitCover.Encoding

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {V : Finset ℕ} {E : List Pick} {a b : Pick}

lemma mem_dart : a ∈ darts E ↔ GraphAdj E a.1 a.2 := by
  rcases a with ⟨u,v⟩
  simp [darts,GraphAdj,Prod.swap]

lemma dart_valid (h : ValidGraph V E) (e : a ∈ darts E) :
    a.1 ∈ V ∧ a.2 ∈ V ∧ a.1 ≠ a.2 := by
  rcases (mem_dart.mp e) with f|f
  · obtain ⟨s,t,v⟩ := h.2 _ f
    exact ⟨s,t,v.ne⟩
  obtain ⟨s,t,v⟩ := h.2 _ f
  exact ⟨t,s,v.ne.symm⟩

lemma rev_adj {u v : ℕ} (a : GraphAdj E u v) : GraphAdj E v u := Or.symm a

/-- `thm:arcs` Coloring consecutive directed edges and coloring the underlying graph. -/
theorem Proof.dart_color (V : Finset ℕ) (E : List Pick) (hg : ValidGraph V E) (k : ℕ) :
    Coloring (darts E) meets k ↔ Coloring V (GraphAdj E) (middle k) := by
  constructor
  · rintro ⟨c,p,q⟩
    let out (u : ℕ) := ((darts E).filter (fun a => a.1 = u)).image c
    have d (u : ℕ) : out u ⊆ range k := by
      intro z h
      obtain ⟨a,m,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (p _ (mem_filter.mp m).1)
    have incomparable (u v : ℕ) (e : GraphAdj E u v) : ¬out u ⊆ out v := by
      intro h
      have m : (u,v) ∈ darts E := mem_dart.mpr e
      have w : c (u,v) ∈ out u := mem_image.mpr ⟨_,mem_filter.mpr ⟨m,rfl⟩,rfl⟩
      obtain ⟨b,s,t⟩ := mem_image.mp (h w)
      obtain ⟨r,k⟩ := mem_filter.mp s
      exact q b r (u,v) m (.inl k) t
    obtain ⟨code,n,chain⟩ := Proof.chain_labels k
    refine ⟨code ∘ out,fun _ _ => n _ (d _),?_⟩
    intro u _ v _ e a
    exact (chain _ (d u) _ (d v) a).elim (incomparable _ _ e) (incomparable _ _ (rev_adj e))
  rintro ⟨c,p,q⟩
  obtain ⟨_,key,n,inj⟩ := Proof.middle_sets k
  have diff : ∀ a ∈ darts E, ∃ i, i ∈ key (c a.1) ∧ i ∉ key (c a.2) := by
    intro a e
    obtain ⟨l,r,_⟩ := dart_valid hg e
    by_contra! h
    exact q _ l _ r (mem_dart.mp e)
      (inj _ (p _ l) _ (p _ r) (fun i m => h i m))
  choose! g s t using diff
  refine ⟨g,fun a e => mem_range.mp (n _ (p _ (dart_valid hg e).1) (s a e)),?_⟩
  intro a ha b hb ad he
  rcases ad with e|e
  · exact t b hb (by rw [← he,← e]; exact s a ha)
  exact t a ha (by rw [he,e]; exact s b hb)

/-- `lem:three` The middle layer has at least three members once the budget reaches three. -/
theorem Proof.middle_lower (k : ℕ) (hk : 3 ≤ k) :
    3 ≤ middle k ∧ middle 3 = 3 := by
  exact ⟨hk.trans (Proof.middle_sets k).1,rfl⟩

end ExplicitCover
