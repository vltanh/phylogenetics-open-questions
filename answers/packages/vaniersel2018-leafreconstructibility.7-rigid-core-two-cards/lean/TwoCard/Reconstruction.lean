import TwoCard.Factor

namespace TwoCard

theorem rigid_insertion_mark {X : Finset ℕ} {C : Graph}
    {a b c d p q x : ℕ} (hc : Supported C) (hr : Rigid X C)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion C c d q x)
    (f : Iso (insert x X) (insertEdge C a b p x) (insertEdge C c d q x)) :
    ({a, b} : Finset ℕ) = {c, d} := by
  let core := insertionDescend hc hc g h f
  have hm := descend_mark hc hc g h f
  have ha := hr core a g.a_mem
  have hb := hr core b g.b_mem
  change ({a, b} : Finset ℕ).image core.toFun = {c, d} at hm
  simpa [ha, hb] using hm

theorem two_insertions_first_in_card {C : Graph} {a b c d p q x y : ℕ}
    (g : TwoInsertions C a b c d p q x y) :
    EdgeInsertion (insertEdge C c d q y) a b p x := by
  have hpq : p ≠ q := by intro h; simpa [h] using g.fresh_nodup
  have hpy : p ≠ y := by intro h; simpa [h] using g.fresh_nodup
  have hxq : x ≠ q := by intro h; simpa [h] using g.fresh_nodup
  have hxy : x ≠ y := by intro h; simpa [h] using g.fresh_nodup
  have haq : a ≠ q := fun h => g.second.p_fresh (h ▸ g.first.a_mem)
  have hbq : b ≠ q := fun h => g.second.p_fresh (h ▸ g.first.b_mem)
  have hcoef : (insertEdge C c d q y).arc a b = 1 := by
    have ho := edge_off_pair g.first.ends_ne g.second.ends_ne g.edges_ne
    simp only [insertEdge, g.first.edge_present, ho]
    simp [edge, delta, haq, hbq]
  refine ⟨Finset.mem_union_left _ g.first.a_mem,
    Finset.mem_union_left _ g.first.b_mem, hcoef, g.first.ends_ne, ?_, ?_, g.first.px_ne⟩
  · simp [insertEdge, g.first.p_fresh, hpq, hpy]
  · simp [insertEdge, g.first.x_fresh, hxq, hxy]

/-- Any simple binary leaf preimage can be put into the coordinates of an
isomorphic card. Its attachment is transported, not supplied as a premise. -/
theorem normalize_preimage {X : Finset ℕ} {G A B : Graph} {x p : ℕ}
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (d : LeafDeletion G x A) (f : Iso X A B)
    (hX : X ⊆ A.vertices) (hp : p ∉ B.vertices) (hx : x ∉ B.vertices)
    (hpx : p ≠ x) :
    ∃ _g : EdgeInsertion B (f.toFun d.left) (f.toFun d.right) p x,
      Nonempty (Iso (insert x X) G
        (insertEdge B (f.toFun d.left) (f.toFun d.right) p x)) := by
  let gd := simple_card_insertion hG hA d
  have g : EdgeInsertion B (f.toFun d.left) (f.toFun d.right) p x := by
    refine ⟨f.map_vertex _ gd.a_mem, f.map_vertex _ gd.b_mem, ?_, ?_, hp, hx, hpx⟩
    · exact (f.map_arc _ gd.a_mem _ gd.b_mem).trans gd.edge_present
    · intro he
      exact gd.ends_ne (f.injective_on gd.a_mem gd.b_mem he)
  refine ⟨g, ⟨?_⟩⟩
  conv => arg 2; rw [binary_inverse hG.2.1 d]
  exact insertionLift hA.1 hB.1 hX gd g f (Or.inl ⟨rfl, rfl⟩)

/-- Core reconstruction from two actual raw-deletion witnesses and their
card isomorphisms. The competitor is not required to come with a common
core, an attachment chart, or a reconstruction correspondence. -/
theorem rigid_two_card_reconstruction {Y : Finset ℕ} {C G A B : Graph}
    {a b c d p q x y : ℕ}
    (hc : Simple C) (hr : Rigid Y C) (hY : Y ⊆ C.vertices)
    (g : TwoInsertions C a b c d p q x y)
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (dx : LeafDeletion G x A) (dy : LeafDeletion G y B)
    (fx : Iso (insert y Y) A (insertEdge C c d q y))
    (fy : Iso (insert x Y) B (insertEdge C a b p x)) :
    Equivalent (insert x (insert y Y)) G
      (insertEdge (insertEdge C c d q y) a b p x) := by
  let A₀ := insertEdge C c d q y
  let B₀ := insertEdge C a b p x
  have hA₀ : Simple A₀ := insertion_simple hc g.second
  have hB₀ : Simple B₀ := insertion_simple hc g.first
  let gt := two_insertions_first_in_card g
  have hYA₀ : insert y Y ⊆ A₀.vertices := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [A₀, insertEdge]
    · exact Finset.mem_union_left _ (hY hz)
  have hYA : insert y Y ⊆ A.vertices := by
    intro z hz
    have hm := fx.inv_vertex z (hYA₀ hz)
    simpa [fx.inv_fix z hz] using hm
  obtain ⟨gn, ⟨fn⟩⟩ := normalize_preimage hG hA hA₀ dx fx hYA
    gt.p_fresh gt.x_fresh gt.px_ne
  let u := fx.toFun dx.left
  let v := fx.toFun dx.right
  let K := insertEdge A₀ u v p x
  change EdgeInsertion A₀ u v p x at gn
  change Iso (insert x (insert y Y)) G K at fn
  obtain ⟨F⟩ := second_factorization hc g.second gn
  let D := insertEdge C F.left F.right F.parent x
  have hD : Simple D := insertion_simple hc F.base
  have gb := simple_card_insertion hG hB dy
  have fwhole : Iso (insert y (insert x Y))
      (insertEdge B dy.left dy.right dy.parent y)
      (insertEdge D F.outerLeft F.outerRight F.outerParent y) := by
    rw [← binary_inverse hG.2.1 dy]
    change Iso (insert y (insert x Y)) G
      (insertEdge (insertEdge C F.left F.right F.parent x)
        F.outerLeft F.outerRight F.outerParent y)
    rw [← F.equation]
    simpa [Finset.insert_comm, K, A₀, u, v] using fn
  let fBD : Iso (insert x Y) B D := insertionDescend hB.1 hD.1 gb F.outer fwhole
  let fDB₀ : Iso (insert x Y) D B₀ := fBD.symm.trans fy
  have hm : ({F.left, F.right} : Finset ℕ) = {a, b} :=
    rigid_insertion_mark hc.1 hr F.base g.first fDB₀
  have huv : ({u, v} : Finset ℕ) = {a, b} := by
    rcases F.mark_cases with ⟨hf, _⟩ | hf
    · exact hf.symm.trans hm
    · exact (g.edges_ne (hm.symm.trans hf)).elim
  have fk : Iso (insert x (insert y Y)) K
      (insertEdge A₀ a b p x) :=
    insertionLift hA₀.1 hA₀.1 hYA₀ gn gt (Iso.refl (insert y Y) A₀)
      (by simpa [Iso.refl] using pair_eq_cases gn.ends_ne gt.ends_ne huv)
  exact ⟨fn.trans fk⟩

end TwoCard
