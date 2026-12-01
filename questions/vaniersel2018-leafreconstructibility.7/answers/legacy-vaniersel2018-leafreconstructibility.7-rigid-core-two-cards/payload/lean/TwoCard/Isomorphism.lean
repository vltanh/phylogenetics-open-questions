import TwoCard.Local

namespace TwoCard

namespace Iso

def refl (X : Finset ℕ) (G : Graph) : Iso X G G where
  toFun := id
  invFun := id
  map_vertex := fun _ h => h
  inv_vertex := fun _ h => h
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  map_arc := fun _ _ _ _ => rfl
  fix := fun _ _ => rfl
  inv_fix := fun _ _ => rfl

def symm {X : Finset ℕ} {G H : Graph} (f : Iso X G H) : Iso X H G where
  toFun := f.invFun
  invFun := f.toFun
  map_vertex := f.inv_vertex
  inv_vertex := f.map_vertex
  left_inv := f.right_inv
  right_inv := f.left_inv
  map_arc := by
    intro u hu v hv
    have h := f.map_arc (f.invFun u) (f.inv_vertex u hu)
      (f.invFun v) (f.inv_vertex v hv)
    simpa [f.right_inv u hu, f.right_inv v hv] using h.symm
  fix := f.inv_fix
  inv_fix := f.fix

def trans {X : Finset ℕ} {G H K : Graph} (f : Iso X G H)
    (g : Iso X H K) : Iso X G K where
  toFun := g.toFun ∘ f.toFun
  invFun := f.invFun ∘ g.invFun
  map_vertex := fun v hv => g.map_vertex _ (f.map_vertex v hv)
  inv_vertex := fun v hv => f.inv_vertex _ (g.inv_vertex v hv)
  left_inv := by
    intro v hv
    simp [Function.comp_def, g.left_inv _ (f.map_vertex v hv), f.left_inv v hv]
  right_inv := by
    intro v hv
    simp [Function.comp_def, f.right_inv _ (g.inv_vertex v hv), g.right_inv v hv]
  map_arc := by
    intro u hu v hv
    exact (g.map_arc _ (f.map_vertex u hu) _ (f.map_vertex v hv)).trans
      (f.map_arc u hu v hv)
  fix := by intro x hx; simp [Function.comp_def, f.fix x hx, g.fix x hx]
  inv_fix := by intro x hx; simp [Function.comp_def, f.inv_fix x hx, g.inv_fix x hx]

def forget {X Y : Finset ℕ} {G H : Graph} (f : Iso X G H) (h : Y ⊆ X) :
    Iso Y G H := { f with
      fix := fun x hx => f.fix x (h hx)
      inv_fix := fun x hx => f.inv_fix x (h hx) }

theorem injective_on {X : Finset ℕ} {G H : Graph} (f : Iso X G H)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices)
    (h : f.toFun u = f.toFun v) : u = v := by
  have hi := congrArg f.invFun h
  simpa [f.left_inv u hu, f.left_inv v hv] using hi

theorem delta_map {X : Finset ℕ} {G H : Graph} (f : Iso X G H)
    {u v : ℕ} (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    delta (f.toFun u) (f.toFun v) = delta u v := by
  by_cases h : u = v
  · simp [h, delta]
  · have hn : f.toFun u ≠ f.toFun v := fun he => h (f.injective_on hu hv he)
    simp [delta, h, hn]

end Iso

theorem rigid_iso_unique {X : Finset ℕ} {C D : Graph}
    (hr : Rigid X C) (f g : Iso X D C) :
    ∀ v ∈ D.vertices, f.toFun v = g.toFun v := by
  intro v hv
  have h := hr (f.symm.trans g) (f.toFun v) (f.map_vertex v hv)
  simpa [Iso.trans, Iso.symm, Function.comp_def, f.left_inv v hv] using h.symm

/-- An isomorphism fixing an inserted leaf must fix its parent as well. -/
theorem insertion_parent_map {X : Finset ℕ} {C D : Graph}
    {a b c d p q x : ℕ} (hc : Supported C) (hd : Supported D)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso (insert x X) (insertEdge C a b p x) (insertEdge D c d q x)) :
    f.toFun p = q := by
  have hp : p ∈ (insertEdge C a b p x).vertices := by simp [insertEdge]
  have hx : x ∈ (insertEdge C a b p x).vertices := by simp [insertEdge]
  have hs := f.map_arc x hx p hp
  rw [f.fix x (by simp)] at hs
  rw [(inserted_neighbourhoods hd h).1.2.2.2,
    (inserted_neighbourhoods hc g).1.2.2.2] at hs
  by_contra hn
  simp [delta, hn] at hs

theorem insertion_core_map {X : Finset ℕ} {C D : Graph}
    {a b c d p q x : ℕ} (hc : Supported C) (hd : Supported D)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso (insert x X) (insertEdge C a b p x) (insertEdge D c d q x)) :
    ∀ v ∈ C.vertices, f.toFun v ∈ D.vertices := by
  intro v hv
  have hvi : v ∈ (insertEdge C a b p x).vertices := Finset.mem_union_left _ hv
  have hp : p ∈ (insertEdge C a b p x).vertices := by simp [insertEdge]
  have hx : x ∈ (insertEdge C a b p x).vertices := by simp [insertEdge]
  have hm := f.map_vertex v hvi
  have hfp := insertion_parent_map hc hd g h f
  have hfx := f.fix x (by simp)
  have hq : f.toFun v ≠ q := by
    intro he
    have hvp : v = p := f.injective_on hvi hp (he.trans hfp.symm)
    exact g.p_fresh (hvp ▸ hv)
  have hnx : f.toFun v ≠ x := by
    intro he
    have hvx : v = x := f.injective_on hvi hx (he.trans hfx.symm)
    exact g.x_fresh (hvx ▸ hv)
  simpa [insertEdge, hq, hnx] using hm

/-- The two neighbours of the parent transport as an unordered edge. -/
theorem insertion_endpoints_map {X : Finset ℕ} {C D : Graph}
    {a b c d p q x : ℕ} (hc : Supported C) (hd : Supported D)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso (insert x X) (insertEdge C a b p x) (insertEdge D c d q x)) :
    (f.toFun a = c ∧ f.toFun b = d) ∨
      (f.toFun a = d ∧ f.toFun b = c) := by
  have hfp := insertion_parent_map hc hd g h f
  have ha := insertion_core_map hc hd g h f a g.a_mem
  have hb := insertion_core_map hc hd g h f b g.b_mem
  have hax : a ≠ x := fun he => g.x_fresh (he ▸ g.a_mem)
  have hbx : b ≠ x := fun he => g.x_fresh (he ▸ g.b_mem)
  have hfax : f.toFun a ≠ x := fun he => h.x_fresh (he ▸ ha)
  have hfbx : f.toFun b ≠ x := fun he => h.x_fresh (he ▸ hb)
  have hpa := f.map_arc p (by simp [insertEdge]) a (Finset.mem_union_left _ g.a_mem)
  have hpb := f.map_arc p (by simp [insertEdge]) b (Finset.mem_union_left _ g.b_mem)
  rw [hfp, (inserted_neighbourhoods hd h).2.2.2,
    (inserted_neighbourhoods hc g).2.2.2] at hpa hpb
  have hacd : f.toFun a = c ∨ f.toFun a = d := by
    by_contra hn
    simp only [not_or] at hn
    simp [delta, hax, hfax, g.ends_ne, hn.1, hn.2] at hpa
  have hbcd : f.toFun b = c ∨ f.toFun b = d := by
    by_contra hn
    simp only [not_or] at hn
    simp [delta, hbx, hfbx, g.ends_ne, hn.1, hn.2, eq_comm] at hpb
  have hab : f.toFun a ≠ f.toFun b := by
    intro he
    exact g.ends_ne (f.injective_on (Finset.mem_union_left _ g.a_mem)
      (Finset.mem_union_left _ g.b_mem) he)
  aesop

/-- Actual descent across suppression, including its created edge. -/
def insertionDescend {X : Finset ℕ} {C D : Graph}
    {a b c d p q x : ℕ} (hc : Supported C) (hd : Supported D)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso (insert x X) (insertEdge C a b p x) (insertEdge D c d q x)) :
    Iso X C D where
  toFun := f.toFun
  invFun := f.invFun
  map_vertex := insertion_core_map hc hd g h f
  inv_vertex := insertion_core_map hd hc h g f.symm
  left_inv := fun v hv => f.left_inv v (Finset.mem_union_left _ hv)
  right_inv := fun v hv => f.right_inv v (Finset.mem_union_left _ hv)
  map_arc := by
    intro u hu v hv
    have hfu := insertion_core_map hc hd g h f u hu
    have hfv := insertion_core_map hc hd g h f v hv
    have hup : u ≠ p := fun he => g.p_fresh (he ▸ hu)
    have hux : u ≠ x := fun he => g.x_fresh (he ▸ hu)
    have hvp : v ≠ p := fun he => g.p_fresh (he ▸ hv)
    have hvx : v ≠ x := fun he => g.x_fresh (he ▸ hv)
    have hfuq : f.toFun u ≠ q := fun he => h.p_fresh (he ▸ hfu)
    have hfux : f.toFun u ≠ x := fun he => h.x_fresh (he ▸ hfu)
    have hfvq : f.toFun v ≠ q := fun he => h.p_fresh (he ▸ hfv)
    have hfvx : f.toFun v ≠ x := fun he => h.x_fresh (he ▸ hfv)
    have he : edge c d (f.toFun u) (f.toFun v) = edge a b u v := by
      have hda := f.delta_map (Finset.mem_union_left _ hu) (Finset.mem_union_left _ g.a_mem)
      have hdb := f.delta_map (Finset.mem_union_left _ hu) (Finset.mem_union_left _ g.b_mem)
      have hea := f.delta_map (Finset.mem_union_left _ hv) (Finset.mem_union_left _ g.a_mem)
      have heb := f.delta_map (Finset.mem_union_left _ hv) (Finset.mem_union_left _ g.b_mem)
      rcases insertion_endpoints_map hc hd g h f with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simpa [edge, ha, hb] using congrArg₂ (fun z w : ℤ × ℤ => z.1*w.2+z.2*w.1)
          (Prod.ext hda hdb) (Prod.ext hea heb)
      · simp only [ha, hb] at hda hdb hea heb
        simp only [edge]
        rw [hdb, hea, hda, heb]
        ring
    have hm := f.map_arc u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)
    simp only [insertEdge] at hm
    have hzC1 : edge a p u v = 0 := by simp [edge, delta, hup, hvp]
    have hzC2 : edge p b u v = 0 := by simp [edge, delta, hup, hvp]
    have hzC3 : edge p x u v = 0 := by simp [edge, delta, hup, hvp]
    have hzD1 : edge c q (f.toFun u) (f.toFun v) = 0 := by simp [edge, delta, hfuq, hfvq]
    have hzD2 : edge q d (f.toFun u) (f.toFun v) = 0 := by simp [edge, delta, hfuq, hfvq]
    have hzD3 : edge q x (f.toFun u) (f.toFun v) = 0 := by simp [edge, delta, hfuq, hfvq]
    rw [hzC1, hzC2, hzC3, hzD1, hzD2, hzD3, he] at hm
    omega
  fix := fun z hz => f.fix z (Finset.mem_insert_of_mem hz)
  inv_fix := fun z hz => f.inv_fix z (Finset.mem_insert_of_mem hz)

theorem descend_mark {X : Finset ℕ} {C D : Graph}
    {a b c d p q x : ℕ} (hc : Supported C) (hd : Supported D)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso (insert x X) (insertEdge C a b p x) (insertEdge D c d q x)) :
    ({a, b} : Finset ℕ).image (insertionDescend hc hd g h f).toFun = {c, d} := by
  rcases insertion_endpoints_map hc hd g h f with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp [insertionDescend, ha, hb, Finset.pair_comm]

end TwoCard
