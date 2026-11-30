import TwoCard.Reconstruction

namespace TwoCard

def Iso.vertexEquiv {X : Finset ℕ} {G H : Graph} (f : Iso X G H) :
    {v // v ∈ G.vertices} ≃ {v // v ∈ H.vertices} where
  toFun v := ⟨f.toFun v.1, f.map_vertex v.1 v.2⟩
  invFun v := ⟨f.invFun v.1, f.inv_vertex v.1 v.2⟩
  left_inv v := Subtype.ext (f.left_inv v.1 v.2)
  right_inv v := Subtype.ext (f.right_inv v.1 v.2)

theorem Iso.card_vertices {X : Finset ℕ} {G H : Graph} (f : Iso X G H) :
    G.vertices.card = H.vertices.card := by
  simpa using Fintype.card_congr f.vertexEquiv

theorem Iso.degree_map {X : Finset ℕ} {G H : Graph} (f : Iso X G H)
    {u : ℕ} (hu : u ∈ G.vertices) : degree H (f.toFun u) = degree G u := by
  classical
  rw [degree, degree, ← Finset.sum_coe_sort, ← Finset.sum_coe_sort]
  exact (Fintype.sum_equiv f.vertexEquiv
    (fun v => G.arc u v.1) (fun v => H.arc (f.toFun u) v.1)
    (fun v => (f.map_arc u hu v.1 v.2).symm)).symm

theorem Iso.leaf_map {X : Finset ℕ} {G H : Graph} {x p : ℕ}
    (f : Iso X G H) (hH : Supported H) (hx : x ∈ X) (h : Leaf G x p) :
    Leaf H x (f.toFun p) := by
  rcases h with ⟨hxG, hpG, hxp, row⟩
  have hxH : x ∈ H.vertices := by simpa [f.fix x hx] using f.map_vertex x hxG
  refine ⟨hxH, f.map_vertex p hpG, ?_, ?_⟩
  · intro he
    have hi : x = p := f.injective_on hxG hpG ((f.fix x hx).trans he)
    exact hxp hi
  · intro v
    by_cases hv : v ∈ H.vertices
    · have hi := f.inv_vertex v hv
      have hm := f.map_arc x hxG (f.invFun v) hi
      rw [f.fix x hx, f.right_inv v hv, row] at hm
      have hd := f.delta_map hi hpG
      rw [f.right_inv v hv] at hd
      exact hm.trans hd.symm
    · have hne : v ≠ f.toFun p := fun he => hv (he.symm ▸ f.map_vertex p hpG)
      simp [hH x v (Or.inr hv), delta, hne]

theorem triple_degree {G : Graph} {p x a b : ℕ} (h : Triple G p x a b) :
    degree G p = 3 := by
  have hx : x ∈ G.vertices := h.2.1 (by simp)
  have ha : a ∈ G.vertices := h.2.1 (by simp)
  have hb : b ∈ G.vertices := h.2.1 (by simp)
  simp [degree, h.2.2, Finset.sum_add_distrib, delta, hx, ha, hb]

theorem inserted_vertex_count {C : Graph} {a b p x : ℕ}
    (g : EdgeInsertion C a b p x) :
    (insertEdge C a b p x).vertices.card = C.vertices.card + 2 := by
  have hv : (insertEdge C a b p x).vertices = insert p (insert x C.vertices) := by
    ext v
    simp [insertEdge, or_assoc, or_left_comm, or_comm]
  rw [hv, Finset.card_insert_of_not_mem, Finset.card_insert_of_not_mem g.x_fresh]
  · omega
  · simp [g.p_fresh, g.px_ne]

theorem deleted_vertex_count {G C : Graph} {x : ℕ} (d : LeafDeletion G x C) :
    C.vertices.card + 2 = G.vertices.card := by
  have hp : d.parent ∈ G.vertices.erase x := by
    simp [d.leaf.2.1, d.leaf.2.2.1, eq_comm]
  have hxpos : 0 < G.vertices.card := Finset.card_pos.mpr ⟨x, d.leaf.1⟩
  have hppos : 0 < (G.vertices.erase x).card := Finset.card_pos.mpr ⟨d.parent, hp⟩
  rw [d.card]
  simp only [rawCard]
  rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem d.leaf.1] at *
  omega

theorem erased_leaf_vertex_count {G : Graph} {x p : ℕ} (h : Leaf G x p) :
    (erase G {x}).vertices.card + 1 = G.vertices.card := by
  have hpos : 0 < G.vertices.card := Finset.card_pos.mpr ⟨x, h.1⟩
  simp only [erase, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h.1]
  omega

/-- Restrict an actual labelled isomorphism after ordinary leaf removal. -/
def Iso.erase {X : Finset ℕ} {G H : Graph} (f : Iso X G H) (y : ℕ) (hy : y ∈ X) :
    Iso (X.erase y) (TwoCard.erase G {y}) (TwoCard.erase H {y}) where
  toFun := f.toFun
  invFun := f.invFun
  map_vertex := by
    intro v hv
    have hvG : v ∈ G.vertices := (Finset.mem_sdiff.mp hv).1
    have hvy : v ≠ y := by simpa using (Finset.mem_sdiff.mp hv).2
    have hfy : f.toFun v ≠ y := by
      intro he
      have ht := congrArg f.invFun he
      exact hvy (by simpa [f.left_inv v hvG, f.inv_fix y hy] using ht)
    simpa [TwoCard.erase, hfy] using f.map_vertex v hvG
  inv_vertex := by
    intro v hv
    have hvH : v ∈ H.vertices := (Finset.mem_sdiff.mp hv).1
    have hvy : v ≠ y := by simpa using (Finset.mem_sdiff.mp hv).2
    have hfy : f.invFun v ≠ y := by
      intro he
      have ht := congrArg f.toFun he
      exact hvy (by simpa [f.right_inv v hvH, f.fix y hy] using ht)
    simpa [TwoCard.erase, hfy] using f.inv_vertex v hvH
  left_inv := fun v hv => f.left_inv v (Finset.mem_sdiff.mp hv).1
  right_inv := fun v hv => f.right_inv v (Finset.mem_sdiff.mp hv).1
  map_arc := by
    intro u hu v hv
    have huG := (Finset.mem_sdiff.mp hu).1
    have hvG := (Finset.mem_sdiff.mp hv).1
    have huy : u ≠ y := by simpa using (Finset.mem_sdiff.mp hu).2
    have hvy : v ≠ y := by simpa using (Finset.mem_sdiff.mp hv).2
    have hfuy : f.toFun u ≠ y := by
      intro he
      have ht := congrArg f.invFun he
      exact huy (by simpa [f.left_inv u huG, f.inv_fix y hy] using ht)
    have hfvy : f.toFun v ≠ y := by
      intro he
      have ht := congrArg f.invFun he
      exact hvy (by simpa [f.left_inv v hvG, f.inv_fix y hy] using ht)
    simpa [TwoCard.erase, huy, hvy, hfuy, hfvy] using f.map_arc u huG v hvG
  fix := fun z hz => f.fix z (Finset.mem_erase.mp hz).2
  inv_fix := fun z hz => f.inv_fix z (Finset.mem_erase.mp hz).2

end TwoCard
