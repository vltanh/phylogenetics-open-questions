module

public import PathRealization.Defs

public section

namespace PathRealization

abbrev Witnesses {n m : ℕ} (D : Demand n) :=
  (x y : Fin n) → x < y → (Fin (D.dist x y + 1) ↪ Fin m)

private abbrev Interior {n : ℕ} (D : Demand n) :=
  Σ x : Fin n, Σ y : Fin n, Fin (if x < y then D.dist x y - 1 else 0)

private def usedPosition {n m : ℕ} {D : Demand n} (paths : Witnesses (m := m) D)
    (k : Interior D) : Fin m := by
  obtain ⟨x, y, k⟩ := k
  by_cases h : x < y
  · have hk := k.isLt
    simp only [h, ite_true] at hk
    exact paths x y h ⟨k.val + 1, by omega⟩
  · have hk := k.isLt
    simp only [h, ite_false] at hk
    omega

private noncomputable def usedVertices {n m : ℕ} {D : Demand n}
    (H : LabeledGraph n m) (paths : Witnesses (m := m) D) : Finset (Fin m) :=
  Finset.univ.image H.leaf ∪ Finset.univ.image (usedPosition paths)

private theorem used_card_bound {n m : ℕ} {D : Demand n}
    (H : LabeledGraph n m) (paths : Witnesses (m := m) D) :
    (usedVertices H paths).card ≤ n + positions D := by
  classical
  have interior : Fintype.card (Interior D) = positions D := by
    simp [Interior, positions, Fintype.card_sigma]
  have labels : (Finset.univ.image H.leaf : Finset (Fin m)).card ≤ n := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := H.leaf))
  have internal : (Finset.univ.image (usedPosition paths) : Finset (Fin m)).card ≤ positions D := by
    rw [← interior]
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Interior D))) (f := usedPosition paths))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add labels internal)

private theorem leaf_used {n m : ℕ} {D : Demand n} (H : LabeledGraph n m)
    (paths : Witnesses (m := m) D) (x : Fin n) : H.leaf x ∈ usedVertices H paths := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)

private theorem path_used {n m : ℕ} {D : Demand n} (H : LabeledGraph n m)
    (paths : Witnesses (m := m) D)
    (fits : ∀ x y h, IsPath H.graph (H.leaf x) (H.leaf y) (D.dist x y) (paths x y h))
    {x y : Fin n} (h : x < y) (j : Fin (D.dist x y + 1)) : paths x y h j ∈ usedVertices H paths := by
  by_cases hzero : j = 0
  · rw [hzero, (fits x y h).1]
    exact leaf_used H paths x
  by_cases hlast : j = Fin.last (D.dist x y)
  · rw [hlast, (fits x y h).2.1]
    exact leaf_used H paths y
  have hz : j.val ≠ 0 := fun hz => hzero (Fin.ext hz)
  have hl : j.val ≠ D.dist x y := fun hl => hlast (Fin.ext hl)
  let k : Fin (if x < y then D.dist x y - 1 else 0) := ⟨j.val - 1, by simp only [h, ite_true]; omega⟩
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨x, y, k⟩, Finset.mem_univ _, ?_⟩)
  simp only [usedPosition, dite_eq_left h]
  congr 1
  apply Fin.ext
  dsimp [k]
  omega

private def selectedEdges {n m : ℕ} {D : Demand n} (paths : Witnesses (m := m) D) :
    Fin m → Fin m → Prop := fun u v =>
  ∃ (x y : Fin n) (h : x < y) (i : Fin (D.dist x y)),
    let p := paths x y h
    (p i.castSucc = u ∧ p i.succ = v) ∨ (p i.castSucc = v ∧ p i.succ = u)

private theorem selected_subgraph {n m : ℕ} {D : Demand n} {H : LabeledGraph n m}
    {paths : Witnesses (m := m) D}
    (fits : ∀ x y h, IsPath H.graph (H.leaf x) (H.leaf y) (D.dist x y) (paths x y h))
    {u v : Fin m} (edge : selectedEdges paths u v) : H.graph.Adj u v := by
  obtain ⟨x, y, h, i, edge⟩ := edge
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (fits x y h).2.2 i
  · exact ((fits x y h).2.2 i).symm

private theorem degree_le_of_embedding {k m : ℕ} {G : SimpleGraph (Fin k)} {H : SimpleGraph (Fin m)}
    (e : Fin k ↪ Fin m) (edges : ∀ u v, G.Adj u v → H.Adj (e u) (e v)) (u : Fin k) :
    degree G u ≤ degree H (e u) := by
  unfold degree
  rw [← Set.ncard_image_of_injective _ e.injective]
  exact Set.ncard_le_ncard (by
    rintro _ ⟨v, hv, rfl⟩
    exact edges u v hv)

/-- Restricting a realization to its selected paths gives an admissible quotient within the position bound. -/
theorem admissible_of_realizable {n : ℕ} (hn : 2 ≤ n) (D : Demand n) (hr : Realizable D) :
    Admissible D := by
  classical
  obtain ⟨m, H, network, fits⟩ := hr
  choose paths pathFits using fits
  let U := usedVertices H paths
  let e : U ≃ Fin U.card := Finset.equivFin U
  let f : Fin U.card ↪ Fin m := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let label : Fin n ↪ Fin U.card :=
    (Function.Embedding.codRestrict (↑U : Set (Fin m)) H.leaf (leaf_used H paths)).trans e.toEmbedding
  let G : SimpleGraph (Fin U.card) := {
    Adj := fun u v => selectedEdges paths (f u) (f v)
    symm := ⟨fun _ _ h => by
      obtain ⟨x,y,h,i,h'⟩ := h
      exact ⟨x,y,h,i,h'.symm⟩⟩
    loopless := ⟨fun _ h => H.graph.irrefl (selected_subgraph pathFits h)⟩
  }
  let routes (x y : Fin n) (h : x < y) : Fin (D.dist x y + 1) ↪ Fin U.card :=
    (Function.Embedding.codRestrict (↑U : Set (Fin m)) (paths x y h) (path_used H paths pathFits h)).trans e.toEmbedding
  have label_f (x : Fin n) : f (label x) = H.leaf x := by simp [f, label]; rfl
  have route_f (x y : Fin n) (h : x < y) (i : Fin (D.dist x y + 1)) :
      f (routes x y h i) = paths x y h i := by simp [f, routes]; rfl
  have edge_map (u v : Fin U.card) (h : G.Adj u v) : H.graph.Adj (f u) (f v) :=
    selected_subgraph pathFits h
  have degree_bound := degree_le_of_embedding f edge_map
  have degree_main := network.2
  rw [ite_eq_right (by omega)] at degree_main
  refine ⟨U.card, used_card_bound H paths, ⟨G, label⟩, routes, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    refine ⟨f.injective (by rw [route_f, label_f, (pathFits x y h).1]),
      f.injective (by rw [route_f, label_f, (pathFits x y h).2.1]), ?_⟩
    intro i
    change selectedEdges paths (f (routes x y h i.castSucc)) (f (routes x y h i.succ))
    simp only [route_f]
    exact ⟨x, y, h, i, Or.inl ⟨rfl,rfl⟩⟩
  · intro v
    have hv := (e.symm v).property
    rcases Finset.mem_union.mp hv with ha | hb
    · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ha
      exact Or.inl ⟨x, f.injective ((label_f x).trans hx)⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hb
      obtain ⟨x,y,k⟩ := k
      by_cases h : x < y
      · have hlt := k.isLt
        simp only [h, ite_true] at hlt
        let j : Fin (D.dist x y + 1) := ⟨k.val + 1, by omega⟩
        refine Or.inr ⟨x,y,h,j,f.injective ?_⟩
        rw [route_f]
        simpa [usedPosition, h, j, f] using hk
      · have hlt := k.isLt
        simp only [h, ite_false] at hlt
        omega
  · intro u v
    change selectedEdges paths (f u) (f v) ↔ _
    simp only [selectedEdges]
    constructor
    · rintro ⟨x,y,h,i,edge⟩
      exact ⟨x,y,h,i,by simpa only [← route_f, f.injective.eq_iff] using edge⟩
    · rintro ⟨x,y,h,i,edge⟩
      exact ⟨x,y,h,i,by simpa only [← route_f, f.injective.eq_iff] using edge⟩
  · intro x
    change degree G (label x) = 1
    apply Nat.le_antisymm
    · simpa only [label_f, degree_main.1 x] using (degree_bound (label x))
    · change 0 < (G.neighborSet (label x)).ncard
      apply (Set.ncard_pos (s := G.neighborSet (label x))).2
      have nontrivial : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨y, hy⟩ := exists_ne x
      rcases lt_or_gt_of_ne hy with hy' | hy'
      · have hpos := D.pos y x (ne_of_lt hy')
        let i : Fin (D.dist y x) := ⟨D.dist y x - 1, by omega⟩
        have hi : i.succ = Fin.last (D.dist y x) := Fin.ext (by dsimp [i]; omega)
        refine ⟨routes y x hy' i.castSucc, ?_⟩
        change selectedEdges paths (f (label x)) (f (routes y x hy' i.castSucc))
        refine ⟨y,x,hy',i,Or.inr ⟨(route_f y x hy' _).symm, ?_⟩⟩
        rw [hi, (pathFits y x hy').2.1, label_f]
      · let i : Fin (D.dist x y) := ⟨0, D.pos x y (ne_of_lt hy')⟩
        refine ⟨routes x y hy' i.succ, ?_⟩
        change selectedEdges paths (f (label x)) (f (routes x y hy' i.succ))
        refine ⟨x,y,hy',i,Or.inl ⟨?_, (route_f x y hy' _).symm⟩⟩
        change paths x y hy' 0 = f (label x)
        rw [(pathFits x y hy').1, label_f]
  · intro v hv
    change degree G v ≤ 3
    have hv' (x : Fin n) : H.leaf x ≠ f v := by
      rw [← label_f x]
      exact fun h => hv x (f.injective h)
    exact (degree_bound v).trans (degree_main.2 _ hv').le

end PathRealization
