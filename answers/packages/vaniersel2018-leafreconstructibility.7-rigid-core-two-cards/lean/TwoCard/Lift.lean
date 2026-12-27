import TwoCard.Isomorphism

namespace TwoCard

def liftFun (f : ℕ → ℕ) (p q x v : ℕ) : ℕ :=
  if v = p then q else if v = x then x else f v

theorem liftFun_core {C D : Graph} {a b c d p q x : ℕ}
    (g : EdgeInsertion C a b p x) (_h : EdgeInsertion D c d q x)
    (f : ℕ → ℕ) {v : ℕ} (hv : v ∈ C.vertices) :
    liftFun f p q x v = f v := by
  have hp : v ≠ p := fun he => g.p_fresh (he ▸ hv)
  have hx : v ≠ x := fun he => g.x_fresh (he ▸ hv)
  simp [liftFun, hp, hx]

theorem liftFun_vertex {X : Finset ℕ} {C D : Graph} {a b c d p q x : ℕ}
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso X C D) :
    ∀ v ∈ (insertEdge C a b p x).vertices,
      liftFun f.toFun p q x v ∈ (insertEdge D c d q x).vertices := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · rw [liftFun_core g h f.toFun hv]
    exact Finset.mem_union_left _ (f.map_vertex v hv)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [liftFun, insertEdge, g.px_ne, eq_comm]

theorem liftFun_left_inv {X : Finset ℕ} {C D : Graph} {a b c d p q x : ℕ}
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso X C D) :
    ∀ v ∈ (insertEdge C a b p x).vertices,
      liftFun f.invFun q p x (liftFun f.toFun p q x v) = v := by
  intro v hv
  rcases Finset.mem_union.mp hv with hv | hv
  · rw [liftFun_core g h f.toFun hv,
      liftFun_core h g f.invFun (f.map_vertex v hv), f.left_inv v hv]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [liftFun, g.px_ne, h.px_ne, eq_comm]

theorem edge_natural_on {V : Finset ℕ} (f : ℕ → ℕ)
    (hi : ∀ u ∈ V, ∀ v ∈ V, f u = f v → u = v)
    {a b u v : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hu : u ∈ V) (hv : v ∈ V) :
    edge (f a) (f b) (f u) (f v) = edge a b u v := by
  have hd : ∀ z ∈ V, ∀ w ∈ V, delta (f z) (f w) = delta z w := by
    intro z hz w hw
    by_cases he : z = w
    · simp [he, delta]
    · have hn : f z ≠ f w := fun h => he (hi z hz w hw h)
      simp [delta, he, hn]
  simp only [edge, hd u hu a ha, hd u hu b hb, hd v hv a ha, hd v hv b hb]

theorem liftFun_base_arc {X : Finset ℕ} {C D : Graph} {a b c d p q x : ℕ}
    (hc : Supported C) (hd : Supported D)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso X C D) {u v : ℕ}
    (hu : u ∈ (insertEdge C a b p x).vertices)
    (hv : v ∈ (insertEdge C a b p x).vertices) :
    D.arc (liftFun f.toFun p q x u) (liftFun f.toFun p q x v) = C.arc u v := by
  by_cases huC : u ∈ C.vertices
  · by_cases hvC : v ∈ C.vertices
    · rw [liftFun_core g h f.toFun huC, liftFun_core g h f.toFun hvC]
      exact f.map_arc u huC v hvC
    · have hvc : v = p ∨ v = x := by simpa [insertEdge, hvC] using hv
      rcases hvc with hvc | hvc <;> subst v
      · rw [hc u p (Or.inr g.p_fresh)]
        simpa [liftFun] using hd (liftFun f.toFun p q x u) q (Or.inr h.p_fresh)
      · rw [hc u x (Or.inr g.x_fresh)]
        simpa [liftFun, g.px_ne, eq_comm] using
          hd (liftFun f.toFun p q x u) x (Or.inr h.x_fresh)
  · have huc : u = p ∨ u = x := by simpa [insertEdge, huC] using hu
    rcases huc with huc | huc <;> subst u
    · rw [hc p v (Or.inl g.p_fresh)]
      simpa [liftFun] using hd q (liftFun f.toFun p q x v) (Or.inl h.p_fresh)
    · rw [hc x v (Or.inl g.x_fresh)]
      simpa [liftFun, g.px_ne, eq_comm] using
        hd x (liftFun f.toFun p q x v) (Or.inl h.x_fresh)

/-- Lift an actual core isomorphism over a marked edge insertion.
The proof constructs the new vertex bijection and checks every arc. -/
def insertionLift {X : Finset ℕ} {C D : Graph} {a b c d p q x : ℕ}
    (hc : Supported C) (hd : Supported D) (hX : X ⊆ C.vertices)
    (g : EdgeInsertion C a b p x) (h : EdgeInsertion D c d q x)
    (f : Iso X C D)
    (he : (f.toFun a = c ∧ f.toFun b = d) ∨
      (f.toFun a = d ∧ f.toFun b = c)) :
    Iso (insert x X) (insertEdge C a b p x) (insertEdge D c d q x) where
  toFun := liftFun f.toFun p q x
  invFun := liftFun f.invFun q p x
  map_vertex := liftFun_vertex g h f
  inv_vertex := liftFun_vertex h g f.symm
  left_inv := liftFun_left_inv g h f
  right_inv := liftFun_left_inv h g f.symm
  map_arc := by
    intro u hu v hv
    let F := liftFun f.toFun p q x
    have hinj : ∀ z ∈ (insertEdge C a b p x).vertices,
        ∀ w ∈ (insertEdge C a b p x).vertices, F z = F w → z = w := by
      intro z hz w hw heq
      have ht := congrArg (liftFun f.invFun q p x) heq
      simpa [F, liftFun_left_inv g h f z hz, liftFun_left_inv g h f w hw] using ht
    have ha : a ∈ (insertEdge C a b p x).vertices := Finset.mem_union_left _ g.a_mem
    have hb : b ∈ (insertEdge C a b p x).vertices := Finset.mem_union_left _ g.b_mem
    have hp : p ∈ (insertEdge C a b p x).vertices := by simp [insertEdge]
    have hx : x ∈ (insertEdge C a b p x).vertices := by simp [insertEdge]
    have hfa : F a = f.toFun a := liftFun_core g h f.toFun g.a_mem
    have hfb : F b = f.toFun b := liftFun_core g h f.toFun g.b_mem
    have hfp : F p = q := by simp [F, liftFun]
    have hfx : F x = x := by simp [F, liftFun, g.px_ne, eq_comm]
    have hab := edge_natural_on F hinj ha hb hu hv
    have hap := edge_natural_on F hinj ha hp hu hv
    have hpb := edge_natural_on F hinj hp hb hu hv
    have hpx := edge_natural_on F hinj hp hx hu hv
    have hbase := liftFun_base_arc hc hd g h f hu hv
    change D.arc (F u) (F v) - edge c d (F u) (F v) +
      edge c q (F u) (F v) + edge q d (F u) (F v) + edge q x (F u) (F v) = _
    rw [hbase]
    rcases he with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · simp only [hfa, hfb, hfp, hfx, hac, hbd] at hab hap hpb hpx
      rw [hab, hap, hpb, hpx]
      rfl
    · simp only [hfa, hfb, hfp, hfx, had, hbc] at hab hap hpb hpx
      rw [edge_swap c d, hab, edge_swap c q, hpb, edge_swap q d, hap, hpx]
      simp [insertEdge]
      ring
  fix := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [liftFun, g.px_ne, eq_comm]
    · rw [liftFun_core g h f.toFun (hX hz)]
      exact f.fix z hz
  inv_fix := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp [liftFun, h.px_ne, eq_comm]
    · have hDz : z ∈ D.vertices := by simpa [f.fix z hz] using f.map_vertex z (hX hz)
      rw [liftFun_core h g f.invFun hDz]
      exact f.inv_fix z hz

end TwoCard
