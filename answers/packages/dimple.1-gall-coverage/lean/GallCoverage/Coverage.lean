module

public import GallCoverage.Gall

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

/-- `thm:coverage` -/
theorem allowed_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (large : 3 ≤ taxa.card) (family : Finset (Finset X))
    (allowed : X → Prop) :
    tripleCovers taxa family (fun h _ _ => allowed h) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        allowed a.hybrid → allowed b.hybrid →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  constructor
  · intro cover a b va vb ha _ equal
    have ht := hybrid_mem va
    have paired (x : X) (hx : x ∈ a.left ++ a.right) (y : X)
        (hy : y ∈ a.left ++ a.right) :
        ∃ Y ∈ family, a.hybrid ∈ Y ∧ x ∈ Y ∧ y ∈ Y := by
      obtain ⟨xt,xh⟩ := (occurrence va x).mp hx
      obtain ⟨yt,yh⟩ := (occurrence va y).mp hy
      by_cases h : x = y
      · subst y
        obtain ⟨z,zt,zh,zx⟩ := pivot large ht x
        obtain ⟨Y,hY,hhY,hxY,_⟩ := cover _ ht _ xt _ zt xh.symm zh.symm zx.symm ha
        exact ⟨Y,hY,hhY,hxY,hxY⟩
      exact cover _ ht _ xt _ yt xh.symm yh.symm h ha
    obtain ⟨x,xt,xh,_⟩ := pivot large ht a.hybrid
    have hx := (occurrence va x).mpr ⟨xt,xh⟩
    obtain ⟨Y,hY,hhY,hxY,_⟩ := paired _ hx _ hx
    have he := (anchored_extract va xt xh hhY hxY (equal Y hY)).1
    have same (u : X) : u ∈ a.left ++ a.right ↔ u ∈ b.left ++ b.right := by
      rw [occurrence va,occurrence vb,he]
    refine ⟨he,arms_from_pairs _ _ _ _ va.1.of_cons vb.1.of_cons same ?_ x hx⟩
    intro u hu v hv
    obtain ⟨S,hS,hhS,huS,hvS⟩ := paired u hu v ((same v).mpr hv)
    obtain ⟨ut,uh⟩ := (occurrence va u).mp hu
    exact ⟨S,huS,hvS,(anchored_extract va ut uh hhS huS (equal S hS)).2⟩
  · intro identify h ht x xt y yt hx hy xy ha
    obtain ⟨a,b,va,vb,ea,eb,ne,diff⟩ := swap_pair taxa h x y ht xt yt hx hy xy
    by_contra miss
    apply ne
    refine identify a b va vb (ea.symm ▸ ha) (eb.symm ▸ ha) ?_
    intro Y hY
    exact by_contradiction fun hd => miss ⟨Y,hY,(diff Y).mp hd⟩

/-- `thm:coverage` -/
theorem fixed_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (h : X) (hTaxon : h ∈ taxa) (large : 3 ≤ taxa.card)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa) :
    tripleCovers taxa family (fun a b c => h = a ∨ h = b ∨ h = c) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        a.hybrid = h → b.hybrid = h →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  have _ := hTaxon
  have _ := inside
  rw [←allowed_hybrid_uniform_coverage taxa large family (fun t => t = h)]
  constructor
  · exact fun cover a ha b hb c hc ab ac bc ah => cover a ha b hb c hc ab ac bc (.inl ah.symm)
  · intro cover a ha b hb c hc ab ac bc cond
    rcases cond with e|e|e
    · exact cover a ha b hb c hc ab ac bc e.symm
    · obtain ⟨Y,hY,u,v,w⟩ := cover b hb a ha c hc ab.symm bc ac e.symm
      exact ⟨Y,hY,v,u,w⟩
    · obtain ⟨Y,hY,u,v,w⟩ := cover c hc a ha b hb ac.symm bc.symm ab e.symm
      exact ⟨Y,hY,v,w,u⟩

/-- `thm:coverage` -/
theorem unknown_hybrid_uniform_coverage {X : Type*} [DecidableEq X]
    (taxa : Finset X) (large : 3 ≤ taxa.card)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa) :
    tripleCovers taxa family (fun _ _ _ => True) ↔
      ∀ a b : Gall X, validGall taxa a → validGall taxa b →
        (∀ Y ∈ family, observeGall a Y = observeGall b Y) → sameGall a b := by
  have _ := inside
  rw [allowed_hybrid_uniform_coverage taxa large family (fun _ => True)]
  simp

/-- `lem:transfer` -/
theorem trinet_encoding_transfers_to_selected_subnetworks
    {X N : Type*} [DecidableEq X]
    (taxa : Finset X) (observe : N → Finset X → N)
    (composes : ∀ g A Y, A ⊆ Y → Y ⊆ taxa → observe (observe g Y) A = observe g A)
    (encodes : ∀ g h, (∀ A ⊆ taxa, A.card = 3 → observe g A = observe h A) → g = h)
    (family : Finset (Finset X)) (inside : ∀ Y ∈ family, Y ⊆ taxa)
    (cover : tripleCovers taxa family (fun _ _ _ => True)) :
    ∀ g h, (∀ Y ∈ family, observe g Y = observe h Y) → g = h := by
  intro g h hobs
  apply encodes g h
  intro A hA hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  obtain ⟨Y, hy, ha, hb, hc⟩ := cover a (hA (by simp)) b (hA (by simp)) c (hA (by simp))
    hab hac hbc trivial
  have hsub : ({a, b, c} : Finset X) ⊆ Y := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  rw [← composes g _ _ hsub (inside Y hy), ← composes h _ _ hsub (inside Y hy), hobs Y hy]

end GallCoverageProof
