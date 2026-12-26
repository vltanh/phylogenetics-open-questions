module

public import LevelOneTriples.Anchor
public import LevelOneTriples.Unicycle

set_option autoImplicit false

@[expose] public section

namespace LevelOneTriples

open Finset Relation

variable {G : Network} {X : Finset Taxon} {u v w x y z : Vertex}

variable {C D : List Vertex} {e : Vertex × Vertex}

variable {t a b r : Vertex}


lemma Rooted.has_leaf (h : Rooted G X) (hx : x ∈ G.vertices) :
    ∃ i ∈ X, Reach G x (.leaf i) := by
  obtain ⟨z,hz,hxz,hmin⟩ := h.extremal (Reach G x) ⟨_,hx,same _ _⟩
  cases z with
  | leaf i => exact ⟨i,(h.2.2.2.2.1 i).mp hz,hxz⟩
  | internal m =>
    obtain ⟨⟨i,j⟩,he⟩ := card_pos.mp (h.2.2.2.2.2.2.1 m hz)
    obtain ⟨he',hi⟩ := mem_filter.mp he
    change i = Vertex.internal m at hi
    subst i
    have ha : Arc G (.internal m) j := he'
    exact False.elim (h.arc_ne ha (hmin j (h.ends ha).2.1 (hxz.chain ha.below) ha.below).symm)

lemma Rooted.different (h : Rooted G X) (hr : Arc G G.root u) :
    ∃ v, Arc G G.root v ∧ v ≠ u := by
  have hd := h.2.2.2.2.2.2.2 _ h.1 (by rw [h.2.1]; decide)
  have hp : 0 < G.outdeg G.root := card_pos.mpr ⟨(G.root,u),mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨⟨i,j⟩,h₁,⟨k,l⟩,h₂,hne⟩ := one_lt_card.mp (show 1 < G.outdeg G.root by omega)
  obtain ⟨h₁,hi⟩ := mem_filter.mp h₁
  obtain ⟨h₂,hk⟩ := mem_filter.mp h₂
  change i = G.root at hi
  change k = G.root at hk
  subst i k
  by_cases hju : j = u
  · exact ⟨l,h₂,by intro he; apply hne; simp [he,hju]⟩
  exact ⟨j,h₁,hju⟩

lemma DegreeBoundedTree.acyclic {d : ℕ} (h : DegreeBoundedTree G X d)
    (C : List Vertex) : ¬ IsCycle G C := by
  intro hc
  obtain ⟨v,⟨hv,hi⟩,_⟩ := hc.sink h.1
  exact hi.not_ge (h.2 v hv).1

lemma DegreeBoundedTree.owns {d : ℕ} (h : DegreeBoundedTree G X d)
    (ha : Arc G t a) (hx : Reach G a x) : branch G t a x := by
  refine ⟨ha,hx,?_⟩
  intro i hi ix
  by_contra hn
  obtain ⟨C,hC⟩ := h.1.fan hi ha hn ix hx
  exact h.acyclic C hC.valid

lemma DegreeBoundedTree.root_child {d : ℕ} (h : DegreeBoundedTree G X d)
    (ha : Taxon.a ∈ X) (hb : Taxon.b ∈ X) (i : Taxon) (hi : i ∈ X) :
    ∃ v, branch G G.root v (.leaf i) := by
  have hn : G.root ≠ Vertex.leaf i := by
    intro he
    have hne (j : Taxon) (hj : j ∈ X) : i = j :=
      by_contra fun hh => h.1.no_leaf_reach hi hh (he ▸ h.1.get (h.1.leaf hj))
    exact (show Taxon.a ≠ Taxon.b by decide) ((hne _ ha).symm.trans (hne _ hb))
  obtain ⟨v,hv,vi⟩ := (h.1.get (h.1.leaf hi)).first hn
  exact ⟨_,h.owns hv vi⟩

lemma card_anchors (d : ℕ) (hd : 2 ≤ d) : (treeAnchors d).card = d := by
  rw [treeAnchors,card_union_of_disjoint]
  · rw [card_image_of_injective _ (by intro i j h; cases h; rfl)]
    simp
    omega
  simp [disjoint_left]

lemma anchored (d : ℕ) :
    Taxon.a ∈ treeAnchors d ∧ Taxon.b ∈ treeAnchors d := by simp [treeAnchors]


/-- `thm:degree` -/
theorem tree_color (G : Network) (d : ℕ) (hd : 2 ≤ d) (O : Finset Taxon)
    (h : DegreeBoundedTree G (treeAnchors d ∪ O) d)
    (ho : ∀ i ∈ O, ∀ j, i ≠ .dummy j)
    (apart : ∀ i ∈ treeAnchors d, ∀ j ∈ treeAnchors d, ∀ k ∈ treeAnchors d ∪ O,
      ¬ Displays G ⟨i,j,k⟩)
    (exclude : ∀ j < d-2, ∀ i ∈ O, ¬ Displays G ⟨.dummy j,i,.a⟩) :
    ∃ c, SplitColor G O c := by
  classical
  let Y := treeAnchors d ∪ O
  have ha : Taxon.a ∈ Y := mem_union_left _ (anchored d).1
  have hb : Taxon.b ∈ Y := mem_union_left _ (anchored d).2
  have hL : LevelOne G := fun C _ hc => False.elim (h.acyclic C hc)
  have lca (i : Taxon) (hi : i ∈ Y) (j : Taxon) (hj : j ∈ Y) :=
    cactus_lca G Y h.1 hL _ _ (h.1.leaf hi) (h.1.leaf hj)
  let _ : Nonempty Vertex := ⟨G.root⟩
  choose! f hf using fun i (hi : i ∈ Y) => h.root_child ha hb i hi
  have hdif (i j : Taxon) {a b : Vertex} (hi : branch G G.root a (.leaf i))
      (hj : branch G G.root b (.leaf j)) (hne : a ≠ b) : i ≠ j := by
    rintro rfl
    exact hne (hj.2.2 _ hi.1 hi.2.1)
  have hinj : Set.InjOn f (treeAnchors d) := by
    intro i hi j hj he
    by_contra hij
    have hi' : i ∈ Y := mem_union_left _ hi
    have hj' : j ∈ Y := mem_union_left _ hj
    have h₁ := hf i hi'
    have h₂ := hf j hj'
    rw [← he] at h₂
    obtain ⟨w,hw,hne⟩ := h.1.different h₁.1
    obtain ⟨k,hk,wk⟩ := h.1.has_leaf (h.1.ends hw).2.1
    have h₃ := h.owns hw wk
    obtain ⟨_,hij'⟩ := lca i hi' j hj'
    obtain ⟨_,hik⟩ := lca i hi' k hk
    obtain ⟨_,hjk⟩ := lca j hj' k hk
    exact apart i hi j hj k hk ⟨hij,hdif i k h₁ h₃ hne.symm,hdif j k h₂ h₃ hne.symm,_,_,
      hij',h₁.cross h₃ hne.symm hik h.1,h₂.cross h₃ hne.symm hjk h.1,
      hij'.low h.1 h₁.1 h₁.2.1 h₂.2.1⟩
  have hne := hinj.ne (anchored d).1 (anchored d).2 (by decide)
  have hsub : truthLeaves O ⊆ Y := by
    intro i hi
    simp only [truthLeaves, mem_union, mem_insert, mem_singleton] at hi
    rcases hi with (rfl|rfl)|hi
    · exact ha
    · exact hb
    exact mem_union_right _ hi
  have hcover : (treeAnchors d).image (fun i => (G.root,f i)) =
      G.arcs.filter (fun e : Vertex × Vertex => e.1 = G.root) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨(hf _ (mem_union_left _ hi)).1,rfl⟩
    rw [card_image_of_injOn (by
      intro i hi j hj he
      exact hinj hi hj (congrArg Prod.snd he)),card_anchors d hd]
    exact (h.2 _ h.1.1).2
  refine branches_color h.1 (fun i hi j hj => lca i (hsub hi) j (hsub hj)) hne (hf _ ha) (hf _ hb) ?_
  intro i hi
  have hi' : i ∈ Y := mem_union_right _ hi
  have hfi := hf i hi'
  obtain ⟨j,hj,he⟩ := mem_image.mp (hcover.symm ▸
    show (G.root,f i) ∈ G.arcs.filter (fun e : Vertex × Vertex => e.1 = G.root) from mem_filter.mpr ⟨hfi.1,rfl⟩)
  have hji : f j = f i := congrArg Prod.snd he
  rw [← hji] at hfi
  have hj' : j ∈ Y := mem_union_left _ hj
  simp only [treeAnchors,mem_union,mem_insert,mem_singleton,mem_image,mem_range] at hj
  rcases hj with (rfl|rfl)|⟨k,hk,rfl⟩
  · exact Or.inl hfi
  · exact Or.inr hfi
  have hka : f (.dummy k) ≠ f .a := hinj.ne (by simp [treeAnchors,hk]) (anchored d).1 (by simp)
  have hfk := hf _ hj'
  have hfa := hf _ ha
  obtain ⟨_,hki⟩ := lca _ hj' i hi'
  obtain ⟨_,hka'⟩ := lca _ hj' _ ha
  obtain ⟨_,hia⟩ := lca i hi' _ ha
  exact False.elim (exclude k hk i hi ⟨(ho _ hi k).symm,by simp,hdif _ _ hfi hfa hka,_,_,
    hki, hfk.cross hfa hka hka' h.1, hfi.cross hfa hka hia h.1,
    hki.low h.1 hfk.1 hfk.2.1 hfi.2.1⟩)

end LevelOneTriples
