module
public import BNNICertificates.Children
@[expose] public noncomputable section
namespace BNNICertificates
open scoped Classical
open Finset

variable {C a b s t : Side} {F G H : Topology} {i j n : ℕ}

theorem Hierarchy.parent (h : Hierarchy n H) (hs : s ⊆ («universe» n).erase 0) :
    ∃ a ∈ H, s ⊆ a ∧ ∀ t ∈ H, s ⊆ t → ¬ t ⊂ a := by
  let S := H.filter fun a => s ⊆ a
  obtain ⟨a,ha,low⟩ := exists_min_image S card ⟨_,mem_filter.mpr ⟨h.rest,hs⟩⟩
  obtain ⟨m,e⟩ := mem_filter.mp ha
  exact ⟨a,m,e,fun t ht u z => (card_lt_card z).not_ge (low t (mem_filter.mpr ⟨ht,u⟩))⟩

theorem Hierarchy.width (h : Hierarchy n H) (g : Hierarchy n G) (sub : H ⊆ G)
    (hs : s ∈ G) (two : 2 ≤ s.card) :
    ∃ a ∈ H, 2 ≤ a.card ∧ (children G s).card ≤ (children H a).card := by
  obtain ⟨a,ha,u,low⟩ := h.parent (g.inside _ hs)
  have atwo := two.trans (card_le_card u)
  have pick (b) (hb : b ∈ children G s) : ∃ t ∈ children H a, t ⊆ b := by
    obtain ⟨m,bs⟩ := child hb
    obtain ⟨x,hx⟩ := g.live _ m
    have xs := bs.1 hx
    obtain ⟨t,ht,xt⟩ := h.cover ha atwo (u xs)
    obtain ⟨z,ta⟩ := child ht
    have small : t ⊂ s := by
      have no := fun e => low _ z e ta
      rcases g.lam _ (sub z) _ hs with r|r|r
      · exact ⟨r,no⟩
      · exact False.elim (no r)
      exact False.elim (disjoint_left.mp r xt xs)
    refine ⟨t,ht,?_⟩
    rcases g.lam _ (sub z) _ m with v|v|v
    · exact v
    · by_contra e
      exact (mem_filter.mp hb).2.2 ⟨t,sub z,⟨v,e⟩,small⟩
    exact False.elim (disjoint_left.mp v xt hx)
  choose! f hf hsub using pick
  refine ⟨a,ha,atwo,card_le_card_of_injOn f (fun _ m => hf _ m) ?_⟩
  intro x hx y hy eq
  obtain ⟨i,hi⟩ := h.live _ (child (hf x hx)).1
  by_contra ne
  exact disjoint_left.mp (g.apart hx hy ne) (hsub _ hx hi) (hsub _ hy (eq ▸ hi))

theorem refine_width {d : ℕ} (h : binary n F) (g : binary n G) (v : binary n H)
    (hw : widthAtMost d n F G) (keep : G ∩ F ⊆ H) : widthAtMost d n F H := by
  have sub : clusters n F G ⊆ clusters n F H := by
    intro t ht
    rcases mem_insert.mp ht with eq|m
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    rcases mem_union.mp m with r|r
    · obtain ⟨a,b⟩ := mem_inter.mp r
      exact mem_union_left _ (mem_inter.mpr ⟨a,keep (mem_inter.mpr ⟨b,a⟩)⟩)
    exact mem_union_right _ r
  intro s hs two
  obtain ⟨a,ha,atwo,z⟩ := (consensus h g).width (consensus h v) sub hs two
  exact (Nat.add_le_add_left z _).trans (hw _ ha atwo)

end BNNICertificates
