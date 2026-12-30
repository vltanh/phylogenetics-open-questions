module

public import LocusQuartets.SpeciesTopology

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Species

variable {α : Type*} [DecidableEq α]

namespace Tree

variable {t : Tree α} {M A B : Finset α}

theorem nested {U V : Set α} (hv : t.Valid) (ha : t.Clade U) (hb : t.Clade V) :
    U ⊆ V ∨ V ⊆ U ∨ Disjoint U V := by
  induction t with
  | leaf =>
    rcases ha with rfl | ha
    · exact .inr (.inl hb.subset)
    · simp [Branch,branches] at ha
  | fork l e r f ih jh =>
    obtain ⟨hl,hr,hd⟩ := hv
    rcases ha with rfl | ha
    · exact .inr (.inl hb.subset)
    rcases hb with rfl | hb
    · exact .inl (Clade.subset (.inr ha))
    have hd' := Finset.disjoint_coe.mpr hd
    rcases branch_fork.mp ha with a | a <;> rcases branch_fork.mp hb with b | b
    · exact ih hl a b
    · exact .inr (.inr (hd'.mono a.subset b.subset))
    · exact .inr (.inr (hd'.symm.mono a.subset b.subset))
    · exact jh hr a b

/-- A rooted branch displays this pair in the restriction. -/
def PairOn (t : Tree α) (M A : Finset α) : Prop :=
  A.card = 2 ∧ ∃ b ∈ t.branches, b.1 ∩ M = A

theorem PairOn.subset (h : t.PairOn M A) : A ⊆ M := by
  obtain ⟨_,b,_,rfl⟩ := h
  exact Finset.inter_subset_right

theorem PairOn.marked (h : t.PairOn M A) : A ⊆ t.marks M := by
  obtain ⟨_,b,hb,rfl⟩ := h
  have h : t.Clade (b.1 : Set α) := .inr ⟨b,hb,rfl⟩
  exact Finset.inter_subset_inter_right (show b.1 ⊆ t.tips from h.subset)

theorem PairOn.eq_or_disjoint (hv : t.Valid) (ha : t.PairOn M A) (hb : t.PairOn M B) :
    A = B ∨ Disjoint A B := by
  obtain ⟨h₁,a,ha,rfl⟩ := ha
  obtain ⟨h₂,b,hb,rfl⟩ := hb
  have u : t.Clade (a.1 : Set α) := .inr ⟨a,ha,rfl⟩
  have v : t.Clade (b.1 : Set α) := .inr ⟨b,hb,rfl⟩
  rcases nested hv u v with s | s | s
  · exact .inl (Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_right
      (show a.1 ⊆ b.1 from s)) (by omega))
  · exact .inl (Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_right
      (show b.1 ⊆ a.1 from s)) (by omega)).symm
  · exact .inr ((Finset.disjoint_coe.mp s).mono Finset.inter_subset_left Finset.inter_subset_left)

theorem PairOn.triple_unique (hv : t.Valid) (hm : t.count M = 3)
    (ha : t.PairOn M A) (hb : t.PairOn M B) : A = B := by
  rcases ha.eq_or_disjoint hv hb with h | hd
  · exact h
  · have h := Finset.card_le_card (Finset.union_subset ha.marked hb.marked)
    unfold count at hm
    rw [Finset.card_union_of_disjoint hd, ha.1, hb.1, hm] at h
    omega

theorem triple_length (hv : t.Valid) (hm : t.count M = 3)
    (ha : t.PairOn M A) (w : Population → NNReal) :
    t.lengthFor w M = (t.branches.map (fun b =>
      if b.1 ∩ M = A then (w b.2 : ℝ) else 0)).sum := by
  rw [length_sum]
  congr 1
  apply List.map_congr_left
  intro b hb
  have h : (b.1 ∩ M).card = 2 ↔ b.1 ∩ M = A :=
    ⟨fun h => PairOn.triple_unique hv hm ⟨h,b,hb,rfl⟩ ha, fun h => h ▸ ha.1⟩
  simp only [h]

end Tree

def focus (f : Frame α) : Finset α := {f.x,f.y,f.z,f.w}

theorem focus_card (f : Frame α) : (focus f).card = 4 := by
  simp [focus, f.xy, f.zw, f.xz, f.xw, f.yz, f.yw]

def Side (f : Frame α) (A : Finset α) : Prop := A = {f.x,f.y} ∨ A = {f.z,f.w}

instance (f : Frame α) (A : Finset α) : Decidable (Side f A) := by
  unfold Side
  infer_instance

variable {B : Full α} {f : Frame α} {A : Finset α}

/-- The ordered frame records a displayed quartet exactly when a rooted
branch restricts to one of its two displayed sides. -/
theorem shows_iff :
    f.Shows B.topology ↔ B.tree.PairOn (focus f) {f.x,f.y} ∨ B.tree.PairOn (focus f) {f.z,f.w} := by
  constructor
  · rintro ⟨U,hU,hx,hy,hz,hw⟩
    rcases (B.edge_iff U).mp hU with ⟨b,hb,rfl⟩ | ⟨b,hb,hc⟩
    · change f.x ∈ b.1 at hx
      change f.y ∈ b.1 at hy
      change f.z ∉ b.1 at hz
      change f.w ∉ b.1 at hw
      exact .inl ⟨Finset.card_pair f.xy,b,hb,by
        rw [focus, Finset.inter_insert_of_mem hx, Finset.inter_insert_of_mem hy,
          Finset.inter_insert_of_notMem hz, Finset.inter_singleton_of_notMem hw]
        rfl⟩
    · have x : f.x ∉ b.1 := fun h => (show f.x ∈ Uᶜ from hc.symm ▸ h) hx
      have y : f.y ∉ b.1 := fun h => (show f.y ∈ Uᶜ from hc.symm ▸ h) hy
      have z : f.z ∈ b.1 := show f.z ∈ (b.1 : Set α) by rw [← hc]; exact hz
      have w : f.w ∈ b.1 := show f.w ∈ (b.1 : Set α) by rw [← hc]; exact hw
      exact .inr ⟨Finset.card_pair f.zw,b,hb,by
        rw [focus, Finset.inter_insert_of_notMem x, Finset.inter_insert_of_notMem y,
          Finset.inter_insert_of_mem z, Finset.inter_singleton_of_mem w]⟩
  · rintro (⟨_,b,hb,h⟩ | ⟨_,b,hb,h⟩)
    · have q : ∀ x ∈ focus f, x ∈ b.1 ↔ x = f.x ∨ x = f.y := by
        intro x hx
        simpa [hx] using Finset.ext_iff.mp h x
      exact ⟨_,(B.edge_iff _).mpr (.inl ⟨b,hb,rfl⟩),
        (q _ (by simp [focus])).mpr (.inl rfl), (q _ (by simp [focus])).mpr (.inr rfl),
        fun h => (q _ (by simp [focus]) |>.mp h).elim f.xz.symm f.yz.symm,
        fun h => (q _ (by simp [focus]) |>.mp h).elim f.xw.symm f.yw.symm⟩
    · have q : ∀ x ∈ focus f, x ∈ b.1 ↔ x = f.z ∨ x = f.w := by
        intro x hx
        simpa [hx] using Finset.ext_iff.mp h x
      exact Geometry.Topology.Displays.symm ⟨_,(B.edge_iff _).mpr (.inl ⟨b,hb,rfl⟩),
        (q _ (by simp [focus])).mpr (.inl rfl), (q _ (by simp [focus])).mpr (.inr rfl),
        fun h => (q _ (by simp [focus]) |>.mp h).elim f.xz f.xw,
        fun h => (q _ (by simp [focus]) |>.mp h).elim f.yz f.yw⟩

theorem true_side (hs : f.Shows B.topology) (ha : B.tree.PairOn (focus f) A) : Side f A := by
  have hsub := ha.subset
  have hcard := ha.1
  rcases shows_iff.mp hs with h | h
  · rcases ha.eq_or_disjoint B.valid h with e | hd
    · exact .inl e
    right
    apply Finset.eq_of_subset_of_card_le _ (by rw [hcard,Finset.card_pair f.zw])
    intro x hx
    have h := hsub hx
    simp [focus] at h
    exact Finset.mem_insert.mpr ((h.resolve_left (fun e => Finset.disjoint_left.mp hd hx
      (by simp [e]))).resolve_left (fun e => Finset.disjoint_left.mp hd hx (by simp [e])) |>.imp_right
        Finset.mem_singleton.mpr)
  · rcases ha.eq_or_disjoint B.valid h with e | hd
    · exact .inr e
    left
    apply Finset.eq_of_subset_of_card_le _ (by rw [hcard,Finset.card_pair f.xy])
    intro x hx
    have h := hsub hx
    simp [focus] at h
    rcases h with rfl | rfl | h
    · simp
    · simp
    · exact (Finset.disjoint_left.mp hd hx (by simpa using h)).elim

/-- A quartet's internal length counts precisely the branches projecting
onto its true internal split. -/
theorem quartet_length (hs : f.Shows B.topology) (w : Population → NNReal) :
    B.tree.lengthFor w (focus f) = (B.tree.branches.map (fun b =>
      if Side f (b.1 ∩ focus f) then (w b.2 : ℝ) else 0)).sum := by
  rw [Tree.length_sum]
  congr 1
  apply List.map_congr_left
  intro b hb
  have h : (b.1 ∩ focus f).card = 2 ↔ Side f (b.1 ∩ focus f) := by
    refine ⟨fun h => true_side hs ⟨h,b,hb,rfl⟩, ?_⟩
    rintro (h | h)
    · rw [h,Finset.card_pair f.xy]
    · rw [h,Finset.card_pair f.zw]
  simp only [h]

end LocusQuartets.Species
