import TwoCard.Extension

namespace TwoCard

def extendFun (f : ℕ → ℕ) (x v : ℕ) : ℕ := if v = x then x else f v

theorem attach_supported {C : Graph} {p x : ℕ} (hc : Supported C)
    (hp : p ∈ C.vertices) : Supported (attach C p x) := by
  intro u v h
  rcases h with hu | hv
  · have hn : u ≠ x ∧ u ∉ C.vertices := by simpa [attach] using hu
    have hnp : u ≠ p := fun he => hn.2 (he.symm ▸ hp)
    simp [attach, hc u v (Or.inl hn.2), edge, delta, hn.1, hnp]
  · have hn : v ≠ x ∧ v ∉ C.vertices := by simpa [attach] using hv
    have hnp : v ≠ p := fun he => hn.2 (he.symm ▸ hp)
    simp [attach, hc u v (Or.inr hn.2), edge, delta, hn.1, hnp]

theorem extend_left_inv {X : Finset ℕ} {C D : Graph} {p x : ℕ}
    (f : Iso X C D) (hxC : x ∉ C.vertices) (hxD : x ∉ D.vertices) :
    ∀ v ∈ (attach C p x).vertices,
      extendFun f.invFun x (extendFun f.toFun x v) = v := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · simp [extendFun]
  · have hvx : v ≠ x := fun he => hxC (he ▸ hv)
    have hfvx : f.toFun v ≠ x := fun he => hxD (he ▸ f.map_vertex v hv)
    simp [extendFun, hvx, hfvx, f.left_inv v hv]

def attachLift {X : Finset ℕ} {C D : Graph} {p x : ℕ}
    (hc : Supported C) (hd : Supported D) (hX : X ⊆ C.vertices)
    (hp : p ∈ C.vertices) (hxC : x ∉ C.vertices) (hxD : x ∉ D.vertices)
    (f : Iso X C D) : Iso (insert x X) (attach C p x) (attach D (f.toFun p) x) where
  toFun := extendFun f.toFun x
  invFun := extendFun f.invFun x
  map_vertex := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [extendFun, attach]
    · have hvx : v ≠ x := fun he => hxC (he ▸ hv)
      simpa [extendFun, hvx, attach] using
        Finset.mem_insert_of_mem (f.map_vertex v hv)
  inv_vertex := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [extendFun, attach]
    · have hvx : v ≠ x := fun he => hxD (he ▸ hv)
      simpa [extendFun, hvx, attach] using
        Finset.mem_insert_of_mem (f.inv_vertex v hv)
  left_inv := extend_left_inv f hxC hxD
  right_inv := extend_left_inv f.symm hxD hxC
  map_arc := by
    intro u hu v hv
    let F := extendFun f.toFun x
    have hi : ∀ z ∈ (attach C p x).vertices, ∀ w ∈ (attach C p x).vertices,
        F z = F w → z = w := by
      intro z hz w hw he
      have h := congrArg (extendFun f.invFun x) he
      simpa [F, extend_left_inv f hxC hxD z hz, extend_left_inv f hxC hxD w hw] using h
    have hpx : p ≠ x := fun he => hxC (he ▸ hp)
    have hfp : F p = f.toFun p := by simp [F, extendFun, hpx]
    have hfx : F x = x := by simp [F, extendFun]
    have he := edge_natural_on F hi (Finset.mem_insert_of_mem hp)
      (by simp [attach]) hu hv
    rw [hfp, hfx] at he
    have hb : D.arc (F u) (F v) = C.arc u v := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · simp [F, extendFun, hc x v (Or.inl hxC),
          hd x (F v) (Or.inl hxD)]
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · simp [F, extendFun, hc u x (Or.inr hxC),
            hd (F u) x (Or.inr hxD)]
        · have hux : u ≠ x := fun h => hxC (h ▸ hu)
          have hvx : v ≠ x := fun h => hxC (h ▸ hv)
          simpa [F, extendFun, hux, hvx] using f.map_arc u hu v hv
    change D.arc (F u) (F v) + edge (f.toFun p) x (F u) (F v) = _
    rw [hb, he]
    rfl
  fix := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [extendFun]
    · have hzx : z ≠ x := fun he => hxC (he ▸ hX hz)
      simp [extendFun, hzx, f.fix z hz]
  inv_fix := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [extendFun]
    · have hzD : z ∈ D.vertices := by simpa [f.fix z hz] using f.map_vertex z (hX hz)
      have hzx : z ≠ x := fun he => hxD (he ▸ hzD)
      simp [extendFun, hzx, f.inv_fix z hz]

/-- Retaining both parents is possible only at the existing y-parent. -/
theorem direct_attachment_parent {C : Graph} {c d q y v x s : ℕ}
    (hc : Supported C) (g : EdgeInsertion C c d q y)
    (hx : x ∉ (insertEdge C c d q y).vertices)
    (hl : Leaf (attach (insertEdge C c d q y) v x) y s)
    (hdeg : 4 ≤ degree (attach (insertEdge C c d q y) v x) s) : v = q := by
  have hxq : x ≠ q := fun he => hx (by simp [insertEdge, he])
  have hxy : x ≠ y := fun he => hx (by simp [insertEdge, he])
  have hqy : q ≠ y := g.px_ne
  have hyq : (attach (insertEdge C c d q y) v x).arc y q = 1 := by
    simp [attach, (inserted_neighbourhoods hc g).1.2.2.2,
      edge, delta, hxq, hxy, eq_comm]
  have hsq : s = q := by
    rw [hl.2.2.2] at hyq
    by_contra hn
    simp [delta, hn, eq_comm] at hyq
  subst s
  by_contra hvq
  have ht : Triple (attach (insertEdge C c d q y) v x) q y c d := by
    have ht₀ := (inserted_neighbourhoods hc g).2
    refine ⟨ht₀.1, ?_, ?_⟩
    · intro z hz
      exact Finset.mem_insert_of_mem (ht₀.2.1 hz)
    · intro z
      simp [attach, ht₀.2.2, edge, delta, hxq, hvq, eq_comm]
  have hthree := triple_degree ht
  omega

theorem erase_fan_leaf {C : Graph} {c d q y x : ℕ}
    (hc : Supported C) (g : EdgeInsertion C c d q y)
    (hx : x ∉ (insertEdge C c d q y).vertices) :
    erase (attach (insertEdge C c d q y) q x) {y} = insertEdge C c d q x := by
  have hxy : x ≠ y := fun he => hx (by simp [insertEdge, he])
  have hyc : y ≠ c := fun he => g.x_fresh (he.symm ▸ g.a_mem)
  have hyd : y ≠ d := fun he => g.x_fresh (he.symm ▸ g.b_mem)
  have hyq := Ne.symm g.px_ne
  apply Graph.ext
  · ext z
    simp [erase, attach, insertEdge, g.x_fresh, hyq, hxy, eq_comm]
    aesop
  · intro u v
    by_cases huy : u = y
    · subst u
      simp [erase, attach, insertEdge, hc y v (Or.inl g.x_fresh),
        edge, delta, hyc, hyd, hyq, hxy, eq_comm]
    · by_cases hvy : v = y
      · subst v
        simp [erase, attach, insertEdge, hc u y (Or.inr g.x_fresh),
          edge, delta, hyc, hyd, hyq, hxy, eq_comm]
      · simp [erase, attach, insertEdge, edge, delta, huy, hvy]

end TwoCard
