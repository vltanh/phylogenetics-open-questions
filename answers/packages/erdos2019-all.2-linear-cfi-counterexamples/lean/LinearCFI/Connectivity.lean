import LinearCFI.Paths

namespace LinearCFI
variable {m : ℕ}

def localHom (c : Block m → Bool) (v : Block m) :
    localGraph (isLeft v) (isRight v) (c v) →g graph c where
  toFun := vertexAt v
  map_rel' := fun h => (same_block_adj c v _ _).mpr h

theorem block_reachable (c : Block m → Bool) (v : Block m) (a b : Fin 10) :
    (graph c).Reachable (vertexAt v a) (vertexAt v b) :=
  SimpleGraph.Reachable.map (localHom c v) (local_reachable _ _ _ a b)

theorem connector_zero (c : Block m → Bool) (v w : Block m)
    (h : v.val+1=w.val) : Adj c (vertexAt v 6) (vertexAt w 4) :=
  Or.inr (Or.inl ⟨h, Or.inl ⟨rfl,rfl⟩⟩)

theorem connector_one (c : Block m → Bool) (v w : Block m)
    (h : v.val+1=w.val) : Adj c (vertexAt v 7) (vertexAt w 5) :=
  Or.inr (Or.inl ⟨h, Or.inr ⟨rfl,rfl⟩⟩)

theorem graph_connected (c : Block m → Bool) : (graph c).Connected := by
  have anchors : ∀ i (hi : i < m + 2),
      (graph c).Reachable (vertexAt (first m) 0) (vertexAt ⟨i,hi⟩ 0) := by
    intro i
    induction i with
    | zero =>
        intro hi
        exact .refl _
    | succ i ih =>
        intro hi
        let v : Block m := ⟨i,by omega⟩
        let w : Block m := ⟨i+1,hi⟩
        have hstep : (graph c).Adj (vertexAt v 6) (vertexAt w 4) :=
          connector_zero c v w rfl
        exact ((ih v.isLt).trans (block_reachable c v 0 6)).trans
          (hstep.reachable.trans (block_reachable c w 4 0))
  apply (SimpleGraph.connected_iff_exists_forall_reachable (graph c)).mpr
  refine ⟨vertexAt (first m) 0, ?_⟩
  rintro ⟨v,s⟩
  exact (anchors v.val v.isLt).trans (block_reachable c v 0 s)

/-- Local paths survive deletion of an edge between different blocks. -/
def localHom_delete_cross (c : Block m → Bool) (u w : Vertex m)
    (hne : u.1≠w.1) (v : Block m) :
    localGraph (isLeft v) (isRight v) (c v) →g
      (graph c).deleteEdges {s(u,w)} where
  toFun := vertexAt v
  map_rel' := by
    intro a b h
    refine SimpleGraph.deleteEdges_adj.mpr ⟨(same_block_adj c v a b).mpr h, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · have hva : v = u.1 := congrArg Prod.fst ha
      have hvb : v = w.1 := congrArg Prod.fst hb
      exact hne (hva.symm.trans hvb)
    · have hva : v = w.1 := congrArg Prod.fst ha
      have hvb : v = u.1 := congrArg Prod.fst hb
      exact hne (hvb.symm.trans hva)

/-- A connector always has an alternate route through its companion. -/
theorem connector_bypass (c : Block m → Bool) (u w : Vertex m)
    (h : Connector u w) :
    ((graph c).deleteEdges {s(u,w)}).Reachable u w := by
  rcases u with ⟨v,a⟩
  rcases w with ⟨j,b⟩
  obtain ⟨hstep,hports⟩ := h
  change v.val + 1 = j.val at hstep
  have hne : v≠j := by intro he; subst j; omega
  rcases hports with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let f := localHom_delete_cross c (vertexAt v 6) (vertexAt j 4) hne v
    let g := localHom_delete_cross c (vertexAt v 6) (vertexAt j 4) hne j
    have bridge : ((graph c).deleteEdges {s(vertexAt v 6,vertexAt j 4)}).Adj
        (vertexAt v 7) (vertexAt j 5) := by
      apply SimpleGraph.deleteEdges_adj.mpr
      exact ⟨connector_one c v j hstep, by simp [Sym2.eq_iff, vertexAt]⟩
    exact (SimpleGraph.Reachable.map f (local_reachable _ _ _ 6 7)).trans
      (bridge.reachable.trans (SimpleGraph.Reachable.map g (local_reachable _ _ _ 5 4)))
  · let f := localHom_delete_cross c (vertexAt v 7) (vertexAt j 5) hne v
    let g := localHom_delete_cross c (vertexAt v 7) (vertexAt j 5) hne j
    have bridge : ((graph c).deleteEdges {s(vertexAt v 7,vertexAt j 5)}).Adj
        (vertexAt v 6) (vertexAt j 4) := by
      apply SimpleGraph.deleteEdges_adj.mpr
      exact ⟨connector_zero c v j hstep, by simp [Sym2.eq_iff, vertexAt]⟩
    exact (SimpleGraph.Reachable.map f (local_reachable _ _ _ 7 6)).trans
      (bridge.reachable.trans (SimpleGraph.Reachable.map g (local_reachable _ _ _ 4 5)))

def localHom_delete_local (c : Block m → Bool) (v : Block m) (a b : Fin 10) :
    (localGraph (isLeft v) (isRight v) (c v)).deleteEdges {s(a,b)} →g
      (graph c).deleteEdges {s(vertexAt v a, vertexAt v b)} where
  toFun := vertexAt v
  map_rel' := by
    intro s t h
    rcases SimpleGraph.deleteEdges_adj.mp h with ⟨hadj,hne⟩
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(same_block_adj c v s t).mpr hadj, ?_⟩
    simpa only [Set.mem_singleton_iff, Sym2.eq_iff, vertexAt, Prod.mk.injEq,
      true_and] using hne

theorem label_iff_slot (v : Block m) (s : Fin 10) :
    IsLabel (vertexAt v s) ↔ LeafSlot (isLeft v) (isRight v) s := by
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl w =>
        exact Or.inl (congrArg Prod.snd hx).symm
    | inr b =>
        cases b
        · right; left
          have he := congrArg Prod.fst hx
          have hs := congrArg Prod.snd hx
          simp only [labelVertex, vertexAt] at he hs
          subst v
          exact ⟨(first_flags (m := m)).1, hs.symm⟩
        · right; right
          have he := congrArg Prod.fst hx
          have hs := congrArg Prod.snd hx
          simp only [labelVertex, vertexAt] at he hs
          subst v
          exact ⟨(last_flags (m := m)).2, hs.symm⟩
  · rintro (hs | ⟨hl,hs⟩ | ⟨hr,hs⟩)
    · subst s
      exact ⟨.inl v,rfl⟩
    · have hv : v=first m := by
        apply Fin.ext
        simpa [isLeft, first] using hl
      subst v
      subst s
      exact ⟨.inr false,rfl⟩
    · have hv : v=last m := by
        apply Fin.ext
        simpa [isRight, last] using hr
      subst v
      subst s
      exact ⟨.inr true,rfl⟩

/-- Every edge whose endpoints are not leaves has a route avoiding that edge.
Together with connectedness and the degree calculation this certifies a single
internal blob in the original phylogenetic-network definition. -/
theorem internal_edge_bypass (c : Block m → Bool) (u w : Vertex m)
    (hadj : Adj c u w) (hu : ¬ IsLabel u) (hw : ¬ IsLabel w) :
    ((graph c).deleteEdges {s(u,w)}).Reachable u w := by
  rcases u with ⟨v,a⟩
  rcases w with ⟨j,b⟩
  rcases hadj with ⟨hblock,hlocal⟩ | hcross | hcross
  · change v=j at hblock
    subst j
    change LocalAdj (isLeft v) (isRight v) (c v) a b at hlocal
    have ha : ¬ LeafSlot (isLeft v) (isRight v) a :=
      fun h => hu ((label_iff_slot v a).mpr h)
    have hb : ¬ LeafSlot (isLeft v) (isRight v) b :=
      fun h => hw ((label_iff_slot v b).mpr h)
    rcases hlocal with ⟨e, he | he⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact SimpleGraph.Reachable.map (localHom_delete_local c v _ _)
        (local_edge_bypass _ _ _ e ha hb)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      let edge := localEdge (isLeft v) (isRight v) (c v) e
      have h := SimpleGraph.Reachable.map (localHom_delete_local c v edge.1 edge.2)
        (local_edge_bypass _ _ _ e hb ha)
      change ((graph c).deleteEdges {s(vertexAt v edge.2, vertexAt v edge.1)}).Reachable
        (vertexAt v edge.2) (vertexAt v edge.1)
      have hswap : s(vertexAt v edge.2, vertexAt v edge.1) =
          s(vertexAt v edge.1, vertexAt v edge.2) := Sym2.eq_swap
      rw [hswap]
      exact h.symm
  · exact connector_bypass c _ _ hcross
  · simpa only [Sym2.eq_swap] using (connector_bypass c _ _ hcross).symm

theorem bridge_has_label_endpoint (c : Block m → Bool) (u w : Vertex m)
    (hadj : Adj c u w) (hbridge : (graph c).IsBridge s(u,w)) :
    IsLabel u ∨ IsLabel w := by
  by_contra hn
  push_neg at hn
  exact hbridge (internal_edge_bypass c u w hadj hn.1 hn.2)

end LinearCFI
