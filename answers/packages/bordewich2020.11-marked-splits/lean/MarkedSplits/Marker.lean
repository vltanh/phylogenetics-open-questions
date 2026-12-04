module
public import MarkedSplits.Defs

@[expose] public section
namespace MarkedSplits

/-- The old arc is subdivided once and a new pendant taxon is attached. -/
def insertMarker (G : Graph) (p c u z : V) : Graph :=
  ⟨insert u (insert z G.vertices),
    insert (p,u) (insert (u,c) (insert (u,z) (G.arcs.erase (p,c)))), G.root⟩

theorem marker_size (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    (insertMarker G p c u z).vertices.card = G.vertices.card + 2 ∧
    (insertMarker G p c u z).arcs.card = G.arcs.card + 2 := by
  have hp := (endpoints _ arc).1
  have hc := (endpoints _ arc).2
  have hpu : p ≠ u := fun h => hu (h ▸ hp)
  have hcz : c ≠ z := fun h => hz (h ▸ hc)
  have h1 : (p,u) ∉ G.arcs := fun h => hu (endpoints _ h).2
  have h2 : (u,c) ∉ G.arcs := fun h => hu (endpoints _ h).1
  have h3 : (u,z) ∉ G.arcs := fun h => hu (endpoints _ h).1
  constructor
  · unfold insertMarker
    rw [Finset.card_insert_of_notMem (by simp [hu, huz]), Finset.card_insert_of_notMem hz]
  · unfold insertMarker
    rw [Finset.card_insert_of_notMem (by simp [hpu, h1]),
        Finset.card_insert_of_notMem (by simp [hcz, h2]),
        Finset.card_insert_of_notMem (by simp [h3])]
    have h := Finset.card_erase_add_one arc
    omega

theorem marker_rank (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z) :
    rank (insertMarker G p c u z) = rank G := by
  obtain ⟨hv, ha⟩ := marker_size G p c u z arc endpoints hu hz huz
  unfold rank
  rw [hv, ha]
  omega

/-- Inserting a pendant marker preserves acyclicity of the compact witness. -/
theorem marker_acyclic (G : Graph) (p c u z : V) (arc : (p,c) ∈ G.arcs)
    (endpoints : ∀ e ∈ G.arcs, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
    (hu : u ∉ G.vertices) (hz : z ∉ G.vertices) (huz : u ≠ z)
    (h : V → ℕ) (htop : ∀ e ∈ G.arcs, h e.1 < h e.2) :
    ∃ h' : V → ℕ, ∀ e ∈ (insertMarker G p c u z).arcs, h' e.1 < h' e.2 := by
  let h' : V → ℕ := fun v =>
    if v = u then 2*h p + 1 else if v = z then 2*h p + 2 else 2*h v
  have old (v : V) (hv : v ∈ G.vertices) : h' v = 2*h v := by
    have hne1 : v ≠ u := fun he => hu (he ▸ hv)
    have hne2 : v ≠ z := fun he => hz (he ▸ hv)
    simp [h', hne1, hne2]
  refine ⟨h', ?_⟩
  intro e he
  change e ∈ insert (p,u) (insert (u,c) (insert (u,z) (G.arcs.erase (p,c)))) at he
  have hp := (endpoints _ arc).1
  have hc := (endpoints _ arc).2
  have hpu : h' u = 2*h p+1 := by simp [h']
  have hpz : h' z = 2*h p+2 := by simp [h', Ne.symm huz]
  simp only [Finset.mem_insert, Finset.mem_erase] at he
  rcases he with rfl | rfl | rfl | ⟨_, hm⟩
  · change h' p < h' u
    rw [old p hp, hpu]
    omega
  · change h' u < h' c
    rw [hpu, old c hc]
    have hold : h p < h c := htop (p,c) arc
    omega
  · change h' u < h' z
    rw [hpu, hpz]
    omega
  · rw [old _ (endpoints _ hm).1, old _ (endpoints _ hm).2]
    exact Nat.mul_lt_mul_of_pos_left (htop _ hm) (by decide)

/-- Subdivide a selected arc in a colour image. A colour that does not use the
old arc retains all its arcs. -/
def splitArc (A : Finset Arc) (p c u : V) : Finset Arc :=
  if (p,c) ∈ A then insert (p,u) (insert (u,c) (A.erase (p,c))) else A

theorem split_arc_preserves_path (A : Finset Arc) (p c u a b : V)
    (h : reaches A a b) : reaches (splitArc A p c u) a b := by
  unfold reaches at h ⊢
  induction h with
  | refl => exact .refl
  | @tail x y h e ih =>
    by_cases he : (x,y) = (p,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have hp : (x,u) ∈ splitArc A x y u := by simp [splitArc, e]
      have hc : (u,y) ∈ splitArc A x y u := by simp [splitArc, e]
      exact (ih.tail hp).tail hc
    · have hxy : (x,y) ∈ splitArc A p c u := by
        unfold splitArc
        split_ifs
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,e⟩))
        · exact e
      exact ih.tail hxy

def extendImage (A : Finset Arc) (p c u z : V) : Finset Arc :=
  insert (p,u) (insert (u,z) (splitArc A p c u))

theorem old_path_in_marked_image (A : Finset Arc) (p c u z a b : V)
    (h : reaches A a b) : reaches (extendImage A p c u z) a b := by
  have hs := split_arc_preserves_path A p c u a b h
  clear h
  unfold reaches at hs ⊢
  induction hs with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem e))

theorem new_marker_reachable (A : Finset Arc) (p c u z a : V)
    (h : reaches A a p) : reaches (extendImage A p c u z) a z := by
  have h1 : (p,u) ∈ extendImage A p c u z := by simp [extendImage]
  have h2 : (u,z) ∈ extendImage A p c u z := by simp [extendImage]
  have hs := old_path_in_marked_image A p c u z a p h
  unfold reaches at hs ⊢
  exact (hs.tail h1).tail h2

private theorem arc_post (A : Finset Arc) (a b : V) (h : (a,b) ∈ A) : b ∈ post A a := by
  unfold post
  exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨h,rfl⟩, rfl⟩

theorem colour_branches_at_marker (A : Finset Arc) (p c u z : V) (h : (p,c) ∈ A)
    (hcz : c ≠ z) : 2 ≤ (post (extendImage A p c u z) u).card := by
  have hc : c ∈ post (extendImage A p c u z) u :=
    arc_post _ _ _ (by simp [extendImage, splitArc, h])
  have hz : z ∈ post (extendImage A p c u z) u :=
    arc_post _ _ _ (by simp [extendImage])
  have hin : ({c,z} : Finset V) ⊆ post (extendImage A p c u z) u := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hc
    · rwa [Finset.mem_singleton.mp hv]
  simpa [hcz] using Finset.card_le_card hin

theorem colour_branches_at_original_split (A : Finset Arc) (p c d u z : V)
    (old : (p,d) ∈ A) (hcd : d ≠ c) (hdu : d ≠ u) :
    2 ≤ (post (extendImage A p c u z) p).card := by
  have hd : (p,d) ∈ splitArc A p c u := by
    unfold splitArc
    split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun he => hcd (Prod.mk.inj he).2,old⟩))
    · exact old
  have hd' : d ∈ post (extendImage A p c u z) p :=
    arc_post _ _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd))
  have hu : u ∈ post (extendImage A p c u z) p :=
    arc_post _ _ _ (by simp [extendImage])
  have hin : ({d,u} : Finset V) ⊆ post (extendImage A p c u z) p := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hd'
    · rwa [Finset.mem_singleton.mp hv]
  simpa [hdu] using Finset.card_le_card hin

end MarkedSplits
