module

public import GallCoverage.WingDefs

set_option autoImplicit false

@[expose] public section

namespace GallCoverageProof

open GallCoverageDraft Finset

/-- `lem:marker` -/
theorem matching_tips (left right : ℕ) (hit : 0 < left ↔ 0 < right)
    (cap : left + right ≤ 2) : left + right = 0 ∨ left = 1 ∧ right = 1 := by
  omega

variable {X I J : Type*} {tips : Finset X}

lemma match_cluster (s : TreeSide tips I) (t : TreeSide tips J) (eq : s.sameTriples t)
    (i : I) : ∃ j, s.cluster i = t.cluster j := by
  obtain ⟨x,hx,y,hy,rfl⟩ := s.generate i
  refine ⟨t.join x y,?_⟩
  ext z
  by_cases hz : z ∈ tips
  · exact eq _ hx _ hy _ hz
  exact iff_of_false (fun h => hz (s.inside _ h)) (fun h => hz (t.inside _ h))

/-- `lem:marker` -/
theorem marked_tree {X I J : Type*} {tips : Finset X}
    (s : TreeSide tips I) (t : TreeSide tips J) (eq : s.sameTriples t)
    (a : I) (b : J) (position : s.cluster a = t.cluster b) :
    ∃ e : I ≃ J, e a = b ∧ (∀ i, s.cluster i = t.cluster (e i)) ∧
      ∀ i j, s.parent i j ↔ t.parent (e i) (e j) := by
  choose f hf using match_cluster s t eq
  have rev : t.sameTriples s := fun x hx y hy z hz => (eq x hx y hy z hz).symm
  choose g hg using match_cluster t s rev
  let e : I ≃ J := {
    toFun := f
    invFun := g
    left_inv := fun i => s.injective ((hf i).trans (hg (f i))).symm
    right_inv := fun j => t.injective ((hg j).trans (hf (g j))).symm
  }
  refine ⟨e,t.injective ((hf a).symm.trans position), hf,?_⟩
  intro i j
  have sub (u v : I) : s.cluster u ⊂ s.cluster v ↔ t.cluster (e u) ⊂ t.cluster (e v) := by
    rw [hf u,hf v]
    rfl
  simp only [TreeSide.parent,sub]
  refine and_congr_right (fun _ => not_congr ⟨?_,?_⟩)
  · rintro ⟨q,l,r⟩
    exact ⟨e q,l,r⟩
  · rintro ⟨q,l,r⟩
    obtain ⟨u,rfl⟩ := e.surjective q
    exact ⟨u,l,r⟩

end GallCoverageProof
