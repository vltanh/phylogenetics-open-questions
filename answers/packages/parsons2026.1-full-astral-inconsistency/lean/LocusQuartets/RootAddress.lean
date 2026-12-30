module

public import LocusQuartets.RootCarrier

@[expose] public section

namespace LocusQuartets.Root

/-- The partner of the first focal species under each quartet resolution. -/
def partner : Split → Fin 4
  | .xy => 1
  | .xz => 2
  | .xw => 3

/-- A clade displays a quartet split when it contains exactly two selected
leaves, with the first focal species and its partner on the same side. -/
def Displays (u : Pick) (a : ℕ) (s : Split) : Prop :=
  (below u a).card = 2 ∧ (0 ∈ below u a ↔ partner s ∈ below u a)

variable {p : Pattern} {u : Pick} {m k : ℕ} {l r t w : Tree}

theorem displays_iff (hu : hits u m = 2) (s : Split) :
    Displays u m s ↔ pairing (marked u) m = s := by
  have hm (i : ℕ) : (i ∈ lineages m) ↔ present m (2^i) = 1 := by
    rw [present_single]
    simp
  have hx : (0 ∈ below u m) ↔ present m (2^u.1) = 1 := by
    rw [below, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact hm _
  have hy : (1 ∈ below u m) ↔ present m (2^u.2.1) = 1 := by
    rw [below, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact hm _
  have hz : (2 ∈ below u m) ↔ present m (2^u.2.2.1) = 1 := by
    rw [below, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact hm _
  have hw : (3 ∈ below u m) ↔ present m (2^u.2.2.2) = 1 := by
    rw [below, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact hm _
  have h₁ (i : ℕ) : present m (2^i) ≤ 1 := by unfold present; split <;> omega
  have := h₁ u.1
  have := h₁ u.2.1
  have := h₁ u.2.2.1
  have := h₁ u.2.2.2
  rw [Displays,below_card,hu,and_iff_right rfl,hx]
  simp only [hits,colors,marked] at hu
  cases s <;> simp only [partner,hy,hz,hw,pairing,beq_iff_eq,marked] <;>
    split_ifs <;> simp only [iff_true,iff_false] <;> omega

theorem pairing_displays (hu : hits u m = 2) : Displays u m (pairing (marked u) m) :=
  (displays_iff hu _).mpr rfl

def locate : Tree → Address → Option Tree
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .join l _, false :: x => locate l x
  | .join _ r, true :: x => locate r x

/-- The anchor LCA is the deepest vertex subtending at least three marks. -/
def LeastTriple (u : Pick) (t w : Tree) : Prop :=
  w ∈ t.nodes ∧ 3 ≤ hits u w.mask ∧
    ∀ z ∈ t.nodes, 3 ≤ hits u z.mask → w ∈ z.nodes

theorem LeastTriple.unique {z : Tree} (hw : LeastTriple u t w) (hz : LeastTriple u t z) :
    w = z :=
  Tree.eq_of_node_le (hz.2.2 w hw.1 hw.2.1) (Tree.node_le (hw.2.2 z hz.1 hz.2.1))

private theorem hits_node (u : Pick) (h : w ∈ t.nodes) : hits u w.mask ≤ hits u t.mask := by
  classical
  induction t with
  | leaf m =>
    rw [Tree.nodes, Finset.mem_singleton] at h
    rw [h]
  | join l r hl hr =>
    rw [Tree.nodes, Finset.mem_insert, Finset.mem_union] at h
    rcases h with e|he|he
    · rw [e]
    · exact (hl he).trans (colors_left _ _ _)
    · exact (hr he).trans (colors_right _ _ _)

private theorem LeastTriple.left (h : LeastTriple u l w) (hr : hits u r.mask ≤ 2) :
    LeastTriple u (.join l r) w := by
  classical
  have hw : w ∈ (Tree.join l r).nodes := by
    rw [Tree.nodes, Finset.mem_insert, Finset.mem_union]
    exact .inr (.inl h.1)
  refine ⟨hw,h.2.1,?_⟩
  intro z hz ht
  rw [Tree.nodes, Finset.mem_insert, Finset.mem_union] at hz
  rcases hz with rfl | h₁ | h₂
  · exact hw
  · exact h.2.2 z h₁ ht
  · have := hits_node u h₂
    omega

private theorem LeastTriple.right (h : LeastTriple u r w) (hl : hits u l.mask ≤ 2) :
    LeastTriple u (.join l r) w := by
  classical
  have hw : w ∈ (Tree.join l r).nodes := by
    rw [Tree.nodes, Finset.mem_insert, Finset.mem_union]
    exact .inr (.inr h.1)
  refine ⟨hw,h.2.1,?_⟩
  intro z hz ht
  rw [Tree.nodes, Finset.mem_insert, Finset.mem_union] at hz
  rcases hz with rfl | h₁ | h₂
  · exact hw
  · have := hits_node u h₁
    omega
  · exact h.2.2 z h₂ ht

private theorem leastTriple_root (hl : hits u l.mask ≤ 2) (hr : hits u r.mask ≤ 2)
    (h : 3 ≤ hits u (l.mask ||| r.mask)) : LeastTriple u (.join l r) (.join l r) := by
  classical
  refine ⟨Tree.root_mem _,h,?_⟩
  intro z hz ht
  rw [Tree.nodes, Finset.mem_insert, Finset.mem_union] at hz
  rcases hz with rfl | h₁ | h₂
  · exact Tree.root_mem _
  · have := hits_node u h₁
    omega
  · have := hits_node u h₂
    omega

/-- A nontrivial quartet split is displayed by one of the two child
clades of the anchor. -/
def AnchorAt (u : Pick) (t : Tree) (a : Address) (s : Split) : Prop :=
  ∃ l r, locate t a = some (.join l r) ∧ LeastTriple u t (.join l r) ∧
    (Displays u l.mask s ∨ Displays u r.mask s)

private theorem anchor_exists_aux (hp : SmallCarriers p) (hu : u ∈ copies p m)
    (ht : t.On k) (h : 3 ≤ hits u t.mask) :
    ∃ a s, anchor u t = some (a,s) ∧ AnchorAt u t a s := by
  induction ht with
  | leaf k hk =>
    rw [Tree.mask] at h
    have := hp.leaf hu hk
    omega
  | @join k i j l r _ hd _ hl hr ihl ihr =>
    rw [← hl.mask_eq, ← hr.mask_eq] at hd
    rw [Tree.mask] at h
    have hsum := hits_add u hd
    have hbound := hits_bound u (l.mask ||| r.mask)
    by_cases h₁ : 3 ≤ hits u l.mask
    · obtain ⟨a,s,ha,x,y,he,hw,hs⟩ := ihl h₁
      refine ⟨false :: a,s,?_,x,y,he,hw.left (by omega),hs⟩
      rw [anchor,ite_eq_left h₁,ha]
      rfl
    by_cases h₂ : 3 ≤ hits u r.mask
    · obtain ⟨a,s,ha,x,y,he,hw,hs⟩ := ihr h₂
      refine ⟨true :: a,s,?_,x,y,he,hw.right (by omega),hs⟩
      rw [anchor,ite_eq_right h₁,ite_eq_left h₂,ha]
      rfl
    have hw := leastTriple_root (l := l) (r := r) (by omega) (by omega) h
    by_cases h₃ : hits u l.mask = 2 ∧ 0 < hits u r.mask
    · exact ⟨[],_,by rw [anchor,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃],
        l,r,rfl,hw,.inl (pairing_displays h₃.1)⟩
    have h₄ : hits u r.mask = 2 ∧ 0 < hits u l.mask := by omega
    exact ⟨[],_,by rw [anchor,ite_eq_right h₁,ite_eq_right h₂,ite_eq_right h₃,ite_eq_left h₄],
      l,r,rfl,hw,.inr (pairing_displays h₄.1)⟩

theorem anchor_exists (hp : SmallCarriers p) (hu : u ∈ copies p m) (ht : t.On m) :
    ∃ a s, anchor u t = some (a,s) ∧ AnchorAt u t a s :=
  anchor_exists_aux hp hu ht (by rw [ht.mask_eq, hits_full hu]; decide)

theorem ballot_exists_iff (hp : SmallCarriers p) (hu : u ∈ copies p m) (ht : t.On m) :
    (∃ a s, ballot p u t = some (a,s) ∧ AnchorAt u t a s) ↔
      ∀ l r, Tree.join l r ∈ t.nodes → ∀ q, q.card = 3 →
        AtFork u q l.mask r.mask → spec p l.mask r.mask = true := by
  rw [← tripleTags_iff ht]
  constructor
  · rintro ⟨a,s,h,_⟩
    rw [ballot] at h
    split at h
    · assumption
    · contradiction
  · intro h
    simpa only [ballot,h,ite_true] using anchor_exists hp hu ht

end LocusQuartets.Root
