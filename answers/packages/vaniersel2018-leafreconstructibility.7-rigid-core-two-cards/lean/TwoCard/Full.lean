import TwoCard.Attach

namespace TwoCard

/-- Size-free rigid-core reconstruction, including nonbinary competitors.
The only competitor data are its actual raw cards and card isomorphisms. -/
theorem rigid_two_card_size_free {Y : Finset ℕ} {C G A B : Graph}
    {a b c d p q x y : ℕ}
    (hc : Simple C) (hr : Rigid Y C) (hY : Y ⊆ C.vertices)
    (g : TwoInsertions C a b c d p q x y)
    (hG : Simple G) (hA : Simple A) (hB : Simple B)
    (dx : LeafCard G x A) (dy : LeafCard G y B)
    (fx : Iso (insert y Y) A (insertEdge C c d q y))
    (fy : Iso (insert x Y) B (insertEdge C a b p x)) :
    Equivalent (insert x (insert y Y)) G
      (insertEdge (insertEdge C c d q y) a b p x) := by
  have hcards : A.vertices.card = B.vertices.card := by
    rw [fx.card_vertices, fy.card_vertices,
      inserted_vertex_count g.second, inserted_vertex_count g.first]
  cases dx with
  | suppressed dx =>
    cases dy with
    | suppressed dy =>
      exact rigid_two_card_reconstruction hc hr hY g hG hA hB dx dy fx fy
    | retained py hly hdy hcy =>
      have hxcount := deleted_vertex_count dx
      have hycount : B.vertices.card + 1 = G.vertices.card := by
        rw [hcy]
        exact erased_leaf_vertex_count hly
      omega
  | retained px hlx hdx hcx =>
    cases dy with
    | suppressed dy =>
      have hycount := deleted_vertex_count dy
      have hxcount : A.vertices.card + 1 = G.vertices.card := by
        rw [hcx]
        exact erased_leaf_vertex_count hlx
      omega
    | retained py hly hdy hcy =>
      let A₀ := insertEdge C c d q y
      let B₀ := insertEdge C a b p x
      let v := fx.toFun px
      have hA₀ : Simple A₀ := insertion_simple hc g.second
      let gt := two_insertions_first_in_card g
      have hpA : px ∈ A.vertices := by
        rw [hcx]
        simpa [erase, hlx.2.2.1, eq_comm] using hlx.2.1
      have hxA : x ∉ A.vertices := by rw [hcx]; simp [erase]
      have hYA₀ : insert y Y ⊆ A₀.vertices := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp [A₀, insertEdge]
        · exact Finset.mem_union_left _ (hY hz)
      have hYA : insert y Y ⊆ A.vertices := by
        intro z hz
        simpa [fx.inv_fix z hz] using fx.inv_vertex z (hYA₀ hz)
      have hrestore : G = attach A px x := by
        rw [hcx]
        exact restore_leaf hG.2.1 hlx
      have fn : Iso (insert x (insert y Y)) G (attach A₀ v x) := by
        rw [hrestore]
        exact attachLift hA.1 hA₀.1 hYA hpA hxA gt.x_fresh fx
      have hvA : v ∈ A₀.vertices := fx.map_vertex px hpA
      have hK : Supported (attach A₀ v x) := attach_supported hA₀.1 hvA
      have hlK : Leaf (attach A₀ v x) y (fn.toFun py) :=
        fn.leaf_map hK (by simp) hly
      have hdK : 4 ≤ degree (attach A₀ v x) (fn.toFun py) := by
        rw [fn.degree_map hly.2.1]
        exact hdy
      have hvq : v = q := direct_attachment_parent hc.1 g.second gt.x_fresh hlK hdK
      have hxy : x ≠ y := by intro he; simpa [he] using g.fresh_nodup
      have hyY : y ∉ Y := fun hy => g.second.x_fresh (hY hy)
      have hqx : q ≠ x := by intro he; simpa [he] using g.fresh_nodup
      have hxC : x ∉ C.vertices := g.first.x_fresh
      have ge : EdgeInsertion C c d q x :=
        ⟨g.second.a_mem, g.second.b_mem, g.second.edge_present, g.second.ends_ne,
          g.second.p_fresh, hxC, hqx⟩
      have fe : Iso (insert x Y) B (insertEdge C c d q x) := by
        have f₀ := fn.erase y (by simp)
        rw [← hcy] at f₀
        change Iso ((insert x (insert y Y)).erase y) B
          (erase (attach A₀ v x) {y}) at f₀
        rw [hvq] at f₀
        rw [erase_fan_leaf hc.1 g.second gt.x_fresh] at f₀
        have herr : (insert x (insert y Y)).erase y = insert x Y := by
          ext z
          by_cases he : z = y
          · subst z
            simp [hxy.symm, hyY]
          · simp [he]
        rwa [herr] at f₀
      have hm : ({c, d} : Finset ℕ) = {a, b} :=
        rigid_insertion_mark hc.1 hr ge g.first (fe.symm.trans fy)
      exact (g.edges_ne hm.symm).elim

end TwoCard
