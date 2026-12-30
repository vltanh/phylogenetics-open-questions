module

public import MDCAnomaly.Defs
public import MDCAnomaly.Spectrum
public import MDCAnomaly.Minimum

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

theorem mask_bit (g : Tree) (i : ℕ) : (mask g).testBit i = true ↔ i ∈ taxa g := by
  induction g with
  | leaf j => simp [mask, taxa, Nat.testBit_two_pow, eq_comm]
  | fork a b ih jh => simp [mask, taxa, Nat.testBit_or, ih, jh]

theorem fits (g t : Tree) : (mask g &&& mask t == mask g) = true ↔ taxa g ⊆ taxa t := by
  rw [beq_iff_eq]
  constructor
  · intro he i hi
    have h := congrArg (fun n : ℕ => n.testBit i) he
    simp only [Nat.testBit_and] at h
    rw [(mask_bit _ _).mpr hi] at h
    exact (mask_bit _ _).mp (by simpa using h)
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases e : (mask g).testBit i with
    | false => rfl
    | true => rw [(mask_bit _ _).mpr (h ((mask_bit _ _).mp e))]; rfl

theorem pieces_full (g t : Tree) (h : taxa g ⊆ taxa t) : purePieces g (mask t) = 1 := by
  rw [purePieces.eq_def, (fits g t).mpr h]
  rfl

theorem pieces_split (a b t : Tree) (h : ¬taxa (fork a b) ⊆ taxa t) :
    purePieces (fork a b) (mask t) = purePieces a (mask t) + purePieces b (mask t) := by
  rw [purePieces.eq_def, ite_eq_right (mt (fits _ _).mp h)]

theorem pieces_pos (g t : Tree) (i : ℕ) (hi : i ∈ taxa g) (hj : i ∈ taxa t) :
    0 < purePieces g (mask t) := by
  induction g with
  | leaf k =>
    have he : i = k := by simpa [taxa] using hi
    rw [he] at hj
    rw [pieces_full (leaf k) t (Finset.singleton_subset_iff.mpr hj)]
    exact Nat.zero_lt_one
  | fork a b ih jh =>
    by_cases h : taxa (fork a b) ⊆ taxa t
    · rw [pieces_full _ _ h]; exact Nat.zero_lt_one
    rw [pieces_split _ _ _ h]
    rcases Finset.mem_union.mp hi with e | e
    · have := ih e; omega
    · have := jh e; omega

theorem pieces_disjoint (g t : Tree) (hd : Disjoint (taxa g) (taxa t)) :
    purePieces g (mask t) = 0 := by
  induction g with
  | leaf i =>
    rw [purePieces.eq_def, ite_eq_right]
    intro h
    exact Finset.disjoint_left.mp hd (show i ∈ taxa (leaf i) by simp [taxa])
      ((fits _ _).mp h (by simp [taxa]))
  | fork a b ih jh =>
    obtain ⟨i, hi⟩ := taxa_nonempty (fork a b)
    rw [pieces_split _ _ _ (fun h => Finset.disjoint_left.mp hd hi (h hi))]
    obtain ⟨ha, hb⟩ := Finset.disjoint_union_left.mp hd
    rw [ih ha, jh hb, add_zero]

theorem dc_fork (g a b : Tree) :
    dcCost g (fork a b) =
      (purePieces g (mask (fork a b)) - 1) + (dcCost g a + dcCost g b) := by
  simp [dcCost, internalMasks]

theorem self_part (g : Tree) : part g g := by
  cases g <;> simp [part]

theorem part_taxa (s g : Tree) (h : part s g) : taxa s ⊆ taxa g := by
  induction g with
  | leaf i => rw [part] at h; rw [h]
  | fork a b ih jh =>
    rcases h with rfl | hl | hr
    · exact Finset.Subset.refl _
    · exact Finset.Subset.trans (ih hl) Finset.subset_union_left
    · exact Finset.Subset.trans (jh hr) Finset.subset_union_right

theorem part_trans (a b c : Tree) (ha : part a b) (hb : part b c) : part a c := by
  induction c with
  | leaf i => rw [part] at hb; rwa [← hb]
  | fork x y ih jh =>
    rw [part]
    rcases hb with rfl | h | h
    · exact ha
    · exact Or.inr (Or.inl (ih h))
    · exact Or.inr (Or.inr (jh h))

theorem part_pieces (s g : Tree) (h : part s g) (hg : valid g) :
    purePieces g (mask s) = 1 := by
  induction g with
  | leaf i => rw [part] at h; subst s; exact pieces_full _ _ (Finset.Subset.refl _)
  | fork a b ih jh =>
    by_cases hs : taxa (fork a b) ⊆ taxa s
    · exact pieces_full _ _ hs
    rw [pieces_split _ _ _ hs]
    rcases h with rfl | h | h
    · exact (hs (Finset.Subset.refl _)).elim
    · rw [ih h hg.1, pieces_disjoint b s (hg.2.2.symm.mono_right (part_taxa _ _ h))]
    · rw [jh h hg.2.1, pieces_disjoint a s (hg.2.2.mono_right (part_taxa _ _ h))]

theorem part_cost (s g : Tree) (h : part s g) (hg : valid g) : dcCost g s = 0 := by
  induction s with
  | leaf i => rfl
  | fork a b ih jh =>
    have ha : part a (fork a b) := Or.inr (Or.inl (self_part _))
    have hb : part b (fork a b) := Or.inr (Or.inr (self_part _))
    rw [dc_fork, part_pieces _ _ h hg, ih (part_trans _ _ _ ha h),
      jh (part_trans _ _ _ hb h)]

theorem cost_part_lower (s t g : Tree) (h : part s t)
    (hs : 1 ≤ dcCost g s) : 1 ≤ dcCost g t := by
  induction t with
  | leaf i => rw [part] at h; rwa [← h]
  | fork a b ih jh =>
    rcases h with rfl | hl | hr
    · exact hs
    · rw [dc_fork]; have := ih hl; omega
    · rw [dc_fork]; have := jh hr; omega

end MDCAnomaly
