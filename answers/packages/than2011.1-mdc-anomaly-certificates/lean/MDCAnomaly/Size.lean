module

public import MDCAnomaly.Clades

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

private theorem size_pos (s : Tree) : 0 < leaves s := by
  induction s <;> simp only [leaves] <;> omega

private theorem size_upper (s : Tree) : (taxa s).card ≤ leaves s := by
  induction s with
  | leaf _ => simp [taxa, leaves]
  | fork x y ih jh =>
    rw [taxa, leaves]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih jh)

theorem pieces_bound (g t : Tree) (hg : valid g) :
    purePieces g (mask t) ≤ (taxa g ∩ taxa t).card := by
  induction g with
  | leaf i =>
    by_cases h : i ∈ taxa t
    · have h1 : taxa (leaf i) ⊆ taxa t := Finset.singleton_subset_iff.mpr h
      rw [pieces_full _ _ h1]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨by simp [taxa], h⟩⟩
    rw [pieces_disjoint _ _ (show Disjoint (taxa (leaf i)) (taxa t) by simp [taxa,h])]
    exact Nat.zero_le _
  | fork a b ih jh =>
    by_cases h : taxa (fork a b) ⊆ taxa t
    · obtain ⟨i,hi⟩ := taxa_nonempty (fork a b)
      rw [pieces_full _ _ h]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, h hi⟩⟩
    rw [pieces_split _ _ _ h, taxa, Finset.union_inter_distrib_right]
    rw [Finset.card_union_of_disjoint
      (hg.2.2.mono Finset.inter_subset_left Finset.inter_subset_left)]
    exact Nat.add_le_add (ih hg.1) (jh hg.2.1)

private theorem parent_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a + b ≤ a*b + 1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  nlinarith

private theorem with_top (g s : Tree) (hg : valid g) :
    2 * dcCost g s + leaves s ≤ (leaves s)^2 := by
  induction s with
  | leaf _ => simp [dcCost, internalMasks, leaves]
  | fork a b ih jh =>
    have h : purePieces g (mask (fork a b)) ≤ leaves a + leaves b :=
      (pieces_bound _ _ hg).trans ((Finset.card_le_card Finset.inter_subset_right).trans
        (size_upper (fork a b)))
    have ha := size_pos a
    have hb := size_pos b
    have hh : purePieces g (mask (fork a b)) - 1 ≤ leaves a * leaves b := by
      have := parent_bound _ _ ha hb
      omega
    rw [dc_fork, leaves]
    nlinarith

theorem cost_bound (g s : Tree) (hg : valid g) (ht : taxa g ⊆ taxa s) :
    2 * dcCost g s ≤ (leaves s - 1) * (leaves s - 2) := by
  cases s with
  | leaf _ => simp [dcCost, internalMasks, leaves]
  | fork a b =>
    have p : 2 * dcCost g (fork a b) + 3 * leaves (fork a b) ≤
        (leaves (fork a b))^2 + 2 := by
      rw [dc_fork, pieces_full _ _ ht, leaves]
      norm_num
      nlinarith [with_top g a hg, with_top g b hg, parent_bound _ _ (size_pos a) (size_pos b)]
    have h : 2 ≤ leaves (fork a b) := Nat.add_le_add (size_pos a) (size_pos b)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
    rw [hn] at p ⊢
    rw [show 2 + n - 1 = 1 + n by omega, show 2 + n - 2 = n by omega]
    nlinarith

theorem nni_leaves (s t : Tree) (ht : t ∈ nniMoves s) : leaves t = leaves s := by
  induction s generalizing t with
  | leaf _ => simp [nniMoves] at ht
  | fork a b ih jh =>
    rw [nniMoves.eq_def] at ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with ((⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩) | h) | h
    · rw [leaves, leaves, ih _ hx]
    · rw [leaves, leaves, jh _ hy]
    · cases a with
      | leaf _ => simp at h
      | fork _ _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp only [leaves] <;> omega
    · cases b with
      | leaf _ => simp at h
      | fork _ _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp only [leaves] <;> omega

theorem comb_block (k : ℕ) : block (comb k) ∧ leaves (comb k) = k + 1 := by
  have h (m i : ℕ) (hi : i ∈ taxa (comb m)) : 5 ≤ i ∧ i ≤ m+5 := by
    induction m with
    | zero => simp [comb, taxa] at hi; omega
    | succ m ih =>
      rw [comb, taxa] at hi
      rcases Finset.mem_union.mp hi with hx | hx
      · have := ih hx; omega
      · simp [taxa] at hx; omega
  have hv : valid (comb k) := by
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [comb]
      refine ⟨ih, trivial, Finset.disjoint_left.mpr ?_⟩
      intro i hi h'
      have := h k i hi
      simp [taxa] at h'
      omega
  have hd : Disjoint (taxa (comb k)) (taxa core) := by
    apply Finset.disjoint_left.mpr
    intro i hi h'
    have := h k i hi
    simp [core, taxa] at h'
    omega
  refine ⟨⟨hv,hd⟩, ?_⟩
  clear hv hd
  induction k with
  | zero => rfl
  | succ k ih => rw [comb, leaves, ih, leaves]

end MDCAnomaly
