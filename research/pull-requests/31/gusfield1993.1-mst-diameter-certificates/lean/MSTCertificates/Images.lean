import MSTCertificates.Certificates

namespace MSTCertificates

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

@[simp] theorem Tree.map_root (f : α → β) (t : Tree α) :
    (t.map f).root = f t.root := by
  induction t <;> simp_all [Tree.map, Tree.root]

@[simp] theorem Tree.map_nodes (f : α → β) (t : Tree α) :
    (t.map f).nodes = t.nodes.image f := by
  induction t <;> simp_all [Tree.map, Tree.nodes, Finset.image_union]

theorem Tree.map_cost_of (f : α → β) (da : α → α → ℝ) (db : β → β → ℝ)
    (t : Tree α) :
    (∀ x ∈ t.nodes, ∀ y ∈ t.nodes, db (f x) (f y) = da x y) →
    (t.map f).cost db = t.cost da := by
  induction t with
  | tip a => intro _; rfl
  | graft t u ih₁ ih₂ =>
      intro h
      have ht := ih₁ (by
        intro x hx y hy
        exact h x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
      have hu := ih₂ (by
        intro x hx y hy
        exact h x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
      have he := h t.root (Finset.mem_union_left _ t.root_mem)
        u.root (Finset.mem_union_right _ u.root_mem)
      simp only [Tree.map, Tree.cost, Tree.map_root, ht, hu, he]

/-- Attach a new leaf at any existing vertex, preserving the old root and all
old edges. This is used to restore repeated terminal labels at zero cost. -/
theorem Tree.add_leaf (d : α → α → ℝ) (t : Tree α) :
    ∀ a ∈ t.nodes, ∀ b : α, ∃ u : Tree α,
      u.root = t.root ∧ u.nodes = insert b t.nodes ∧ u.cost d = t.cost d + d a b := by
  induction t with
  | tip x =>
      intro a ha b
      have he : a = x := by simpa [Tree.nodes] using ha
      subst a
      refine ⟨Tree.graft (Tree.tip x) (Tree.tip b), rfl, ?_, ?_⟩
      · ext z
        simp [Tree.nodes, or_comm]
      · simp [Tree.cost, Tree.root]
  | graft t v ih₁ ih₂ =>
      intro a ha b
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases ih₁ a ha b with ⟨u, hr, hn, hc⟩
        refine ⟨Tree.graft u v, hr, ?_, ?_⟩
        · ext z
          simp [Tree.nodes, hn, or_assoc]
        · simp only [Tree.cost, hr, hc]
          ring
      · rcases ih₂ a ha b with ⟨u, hr, hn, hc⟩
        refine ⟨Tree.graft t u, rfl, ?_, ?_⟩
        · ext z
          simp [Tree.nodes, hn, or_assoc, or_left_comm, or_comm]
        · simp only [Tree.cost, hr, hc]
          ring

theorem Tree.zero_saturate {d : α → α → ℝ} (hd : DistanceLaw d)
    (t : Tree α) (S : Finset α) :
    (∀ x ∈ S, ∃ y ∈ t.nodes, d x y = 0) →
    ∃ u : Tree α, u.nodes = t.nodes ∪ S ∧ u.cost d = t.cost d := by
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨t, by simp, rfl⟩
  | @insert x S hx ih =>
      intro h
      rcases ih (fun z hz => h z (Finset.mem_insert_of_mem hz)) with ⟨u, hn, hc⟩
      rcases h x (Finset.mem_insert_self _ _) with ⟨y, hy, hxy⟩
      have hy' : y ∈ u.nodes := by rw [hn]; exact Finset.mem_union_left _ hy
      rcases u.add_leaf d y hy' x with ⟨v, _, hv, he⟩
      refine ⟨v, ?_, ?_⟩
      · rw [hv, hn]
        ext z
        simp [or_assoc, or_left_comm, or_comm]
      · rw [he, hc, hd.symm y x, hxy, add_zero]

/-- Paper Lemma 7: an isometric image preserves the terminal MST value even
when different terminal labels map to the same string. -/
theorem mst_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (hda : DistanceLaw da) (hdb : DistanceLaw db) (f : α → β)
    (hf : ∀ x y, db (f x) (f y) = da x y) {S : Finset α} {M : ℝ}
    (hM : IsMST da S M) : IsMST db (S.image f) M := by
  classical
  rcases hM.1 with ⟨t₀, ht₀, hc₀⟩
  let g : β → α := fun y =>
    if h : y ∈ S.image f then Classical.choose (Finset.mem_image.mp h) else t₀.root
  have hg : ∀ y ∈ S.image f, g y ∈ S ∧ f (g y) = y := by
    intro y hy
    dsimp [g]
    rw [dif_pos hy]
    exact Classical.choose_spec (Finset.mem_image.mp hy)
  constructor
  · refine ⟨t₀.map f, by simp [ht₀], ?_⟩
    rw [t₀.map_cost_of f da db (fun x _ y _ => hf x y), hc₀]
  · intro t ht
    let v := t.map g
    have hv : v.nodes ⊆ S := by
      intro x hx
      rw [Tree.map_nodes] at hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, he⟩
      subst x
      exact (hg y (ht ▸ hy)).1
    have hc : v.cost da = t.cost db := by
      apply t.map_cost_of g db da
      intro x hx y hy
      rw [← hf (g x) (g y), (hg x (ht ▸ hx)).2, (hg y (ht ▸ hy)).2]
    have hz : ∀ x ∈ S, ∃ y ∈ v.nodes, da x y = 0 := by
      intro x hx
      have hfx : f x ∈ S.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      refine ⟨g (f x), ?_, ?_⟩
      · rw [Tree.map_nodes]
        exact Finset.mem_image.mpr ⟨f x, ht.symm ▸ hfx, rfl⟩
      · rw [← hf x (g (f x)), (hg (f x) hfx).2, hdb.self]
    rcases v.zero_saturate hda S hz with ⟨u, hu, huc⟩
    have hu' : u.nodes = S := by simpa [Finset.union_eq_right.mpr hv] using hu
    have h := hM.2 u hu'
    simpa [huc, hc] using h

theorem diameter_isometric_image {da : α → α → ℝ} {db : β → β → ℝ}
    (f : α → β) (hf : ∀ x y, db (f x) (f y) = da x y)
    {S : Finset α} {D : ℝ} (hD : IsDiameter da S D) :
    IsDiameter db (S.image f) D := by
  constructor
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rw [hf]
    exact hD.1 x hx y hy
  · rcases hD.2 with ⟨a, ha, b, hb, he⟩
    exact ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      f b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, by rw [hf, he]⟩

end MSTCertificates
