import SQSStream.Defs

namespace SQSStream

private theorem distinct_four {X : Type*} [DecidableEq X] {u v x y : X}
    (h : ({u,v,x,y} : Finset X).card = 4) :
    u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y := by
  have hl : [u,v,x,y].Nodup := by
    apply List.nodup_iff_length_dedup_eq.mpr
    rw [← List.card_toFinset]
    simpa using h
  simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hl

private theorem edge_enumeration {X : Type*} [DecidableEq X] {u v x y : X} {f : Edge X}
    (h : f ∈ ({u,v,x,y} : Finset X).powersetCard 2) :
    f = edge u v ∨ f = edge u x ∨ f = edge u y ∨ f = edge v x ∨
    f = edge v y ∨ f = edge x y := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp h
  obtain ⟨a,c,hne,rfl⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ ({u,v,x,y} : Finset X) := hs (by simp)
  have hc : c ∈ ({u,v,x,y} : Finset X) := hs (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    first | contradiction | simp only [edge]; aesop (add safe Finset.pair_comm)

/-- An insertion occurs when the five other edges have already appeared. -/
theorem emits_iff_last {X : Type*} [DecidableEq X] (rank : Edge X → ℕ)
    (hinj : injectiveOnEdges rank) (B : Finset X) (hB : B.card = 4) (e : Edge X) :
    EmitsAt rank B e ↔ e ∈ B.powersetCard 2 ∧
      ∀ f ∈ B.powersetCard 2, rank f ≤ rank e := by
  constructor
  · rintro ⟨_,u,v,x,y,rfl,rfl,hux,huy,hvx,hvy,hxy⟩
    obtain ⟨huv,_,_,_,_,_⟩ := distinct_four hB
    refine ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_eq_two.mpr ⟨u,v,huv,rfl⟩⟩, ?_⟩
    · simp [edge, Finset.insert_subset_iff]
    · intro f hf
      rcases edge_enumeration hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact le_rfl
      · exact hux.le
      · exact huy.le
      · exact hvx.le
      · exact hvy.le
      · exact hxy.le
  · rintro ⟨he,hmax⟩
    obtain ⟨hes,hec⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hec
    have hd : (B \ {u,v}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hes, hB, hec]
    obtain ⟨x,y,hxy,hpair⟩ := Finset.card_eq_two.mp hd
    have hquad : B = {u,v,x,y} := by
      rw [← Finset.union_sdiff_of_subset hes, hpair]
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    subst B
    obtain ⟨_,hux,huy,hvx,hvy,_⟩ := distinct_four hB
    have hlt (f : Edge X) (hf : f ∈ ({u,v,x,y} : Finset X).powersetCard 2)
        (hn : f ≠ edge u v) : rank f < rank (edge u v) := by
      apply lt_of_le_of_ne (hmax f hf)
      intro h
      exact hn (hinj f _ (Finset.mem_powersetCard.mp hf).2 hec h)
    have hasEdge {a c : X} (ha : a ∈ ({u,v,x,y} : Finset X))
        (hc : c ∈ ({u,v,x,y} : Finset X)) (hne : a ≠ c) (hnew : c ∉ edge u v) :
        rank (edge a c) < rank (edge u v) := by
      apply hlt _ (Finset.mem_powersetCard.mpr ⟨?_, Finset.card_eq_two.mpr ⟨a,c,hne,rfl⟩⟩)
      · intro h
        exact hnew (h ▸ (show c ∈ edge a c by simp [edge]))
      · simp [Finset.insert_subset_iff, ha, hc]
    have hx : x ∉ edge u v := by simp [edge, Ne.symm hux, Ne.symm hvx]
    have hy : y ∉ edge u v := by simp [edge, Ne.symm huy, Ne.symm hvy]
    exact ⟨hB,u,v,x,y,rfl,rfl,
      hasEdge (by simp) (by simp) hux hx,
      hasEdge (by simp) (by simp) huy hy,
      hasEdge (by simp) (by simp) hvx hx,
      hasEdge (by simp) (by simp) hvy hy,
      hasEdge (by simp) (by simp) hxy hy⟩

theorem emits_once {X : Type*} [DecidableEq X] (rank : Edge X → ℕ)
    (hinj : injectiveOnEdges rank) (B : Finset X) (hB : B.card = 4) :
    ∃! e : Edge X, EmitsAt rank B e := by
  have hne : (B.powersetCard 2).Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image (B.powersetCard 2) rank hne
  refine ⟨e,(emits_iff_last rank hinj B hB e).mpr ⟨he,hmax⟩,?_⟩
  intro f hf
  obtain ⟨hf,hfmax⟩ := (emits_iff_last rank hinj B hB f).mp hf
  exact hinj f e (Finset.mem_powersetCard.mp hf).2 (Finset.mem_powersetCard.mp he).2
    (le_antisymm (hmax f hf) (hfmax e he))

theorem emitted_diameter {X : Type*} [DecidableEq X] (rank : Edge X → ℕ)
    (d : Edge X → ℝ) (hinj : injectiveOnEdges rank)
    (hmon : monotoneOnEdges rank d) (B : Finset X) (e : Edge X)
    (he : EmitsAt rank B e) : diameter d B = (d e : WithBot ℝ) := by
  obtain ⟨hmem,hmax⟩ := (emits_iff_last rank hinj B he.1 e).mp he
  apply le_antisymm
  · apply Finset.sup_le
    intro f hf
    exact WithBot.coe_le_coe.mpr (hmon f e (Finset.mem_powersetCard.mp hf).2
      (Finset.mem_powersetCard.mp hmem).2 (hmax f hf))
  · exact Finset.le_sup (f := fun f => (d f : WithBot ℝ)) hmem

end SQSStream
