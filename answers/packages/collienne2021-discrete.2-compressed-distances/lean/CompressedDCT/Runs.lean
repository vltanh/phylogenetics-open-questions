import CompressedDCT.GapPaths

namespace CompressedDCT

theorem leaves_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α) :
    leaves (plug c t) = leaves t ∪ outside c := by
  induction c with
  | hole => simp [plug, outside]
  | left r c y ih => simp [plug, outside, leaves, ih, Finset.union_assoc]
  | right r x c ih =>
      simp [plug, outside, leaves, ih, Finset.union_assoc,
        Finset.union_comm, Finset.union_left_comm]

/-- Local MRCA statements lift to the full raw tree around the changed edge. -/
theorem lca_plug {α : Type*} [DecidableEq α] (c : Context α) (t : Shape α)
    {a b : α} (ha : a ∈ leaves t) (hb : b ∈ leaves t)
    (hao : a ∉ outside c) (hbo : b ∉ outside c) :
    lca a b (plug c t) = lca a b t := by
  induction c with
  | hole => rfl
  | left r c y ih =>
      have ha' : a ∈ leaves (plug c t) := by simp [leaves_plug, ha]
      have hb' : b ∈ leaves (plug c t) := by simp [leaves_plug, hb]
      have hao' : a ∉ outside c := by
        intro h; apply hao; exact Finset.mem_union_left _ h
      have hbo' : b ∉ outside c := by
        intro h; apply hbo; exact Finset.mem_union_left _ h
      simp only [plug, lca]
      rw [if_pos (show a ∈ leaves (plug c t) ∧ b ∈ leaves (plug c t) from ⟨ha', hb'⟩)]
      exact ih hao' hbo'
  | right r x c ih =>
      have hax : a ∉ leaves x := by
        intro h; apply hao; exact Finset.mem_union_left _ h
      have ha' : a ∈ leaves (plug c t) := by simp [leaves_plug, ha]
      have hb' : b ∈ leaves (plug c t) := by simp [leaves_plug, hb]
      have hao' : a ∉ outside c := by
        intro h; apply hao; exact Finset.mem_union_right _ h
      have hbo' : b ∉ outside c := by
        intro h; apply hbo; exact Finset.mem_union_right _ h
      simp only [plug, lca]
      rw [if_neg (by tauto : ¬(a ∈ leaves x ∧ b ∈ leaves x))]
      rw [if_pos (show a ∈ leaves (plug c t) ∧ b ∈ leaves (plug c t) from ⟨ha', hb'⟩)]
      exact ih hao' hbo'

/-- Every actual crossing, at any depth of a raw tree, drops the MRCA rank by one. -/
theorem crossing_actual {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j k : ℕ} (h : Crossing a b s j t k) :
    j = k + 1 ∧ lca a b s = some j ∧ lca a b t = some k := by
  cases h with
  | rank k t hat noedge => exact ⟨rfl, hat, rank_crossing_lca hat⟩
  | nni k c x y z ha hb hxz hyz hao hbo =>
      have hlocal := nni_crossing_lca k x y z ha hb hxz hyz
      have ha0 : a ∈ leaves (.fork (k + 1) (.fork k x y) z) := by simp [leaves, ha]
      have hb0 : b ∈ leaves (.fork (k + 1) (.fork k x y) z) := by simp [leaves, hb]
      have ha1 : a ∈ leaves (.fork (k + 1) (.fork k x z) y) := by simp [leaves, ha]
      have hb1 : b ∈ leaves (.fork (k + 1) (.fork k x z) y) := by simp [leaves, hb]
      exact ⟨rfl, (lca_plug c _ ha0 hb0 hao hbo).trans hlocal.1,
        (lca_plug c _ ha1 hb1 hao hbo).trans hlocal.2⟩
  | oriented k outer inner c x y z pair hxz hyz hao hbo =>
      have hlocal := nni_oriented_pair_lca k outer inner x y z pair hxz hyz
      have ha0 : a ∈ leaves (forkWith outer (k + 1) (forkWith inner k x y) z) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inl ha)
        · exact Or.inr ha
      have hb0 : b ∈ leaves (forkWith outer (k + 1) (forkWith inner k x y) z) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inr hb
        · exact Or.inl (Or.inl hb)
      have ha1 : a ∈ leaves (forkWith outer (k + 1) (forkWith inner k x z) y) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ha)
      have hb1 : b ∈ leaves (forkWith outer (k + 1) (forkWith inner k x z) y) := by
        simp only [leaves_forkWith, Finset.mem_union]
        rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl hb)
      exact ⟨rfl, (lca_plug c _ ha0 hb0 hao hbo).trans hlocal.1,
        (lca_plug c _ ha1 hb1 hao hbo).trans hlocal.2⟩

/-- The crossing count is derived from raw topology updates, not assumed. -/
theorem crossing_run_count {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {j i c : ℕ} (h : CrossingRun a b s j t i c) :
    j = i + c := by
  induction h with
  | refl => omega
  | step he hr ih =>
      have hh := (crossing_actual he).1
      omega

/-- At most N-1-i events occur in phase i on a tree with N internal nodes. -/
theorem actual_crossing_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N) :
    c ≤ N - (i + 1) := by
  have hc := crossing_run_count h
  omega

/-- A gap jump followed by its occupied-rank crossing has exact MRCA-time cost. -/
theorem pull_event_cost {lo hi : ℕ} (h : lo < hi) :
    (hi - (lo + 1)) + 1 = hi - lo := by omega

/-- The full phase bound follows for an actual raw-tree crossing run. -/
theorem actual_phase_block_bound {α : Type*} [DecidableEq α] {a b : α}
    {s t : Shape α} {N j i c up down : ℕ}
    (h : CrossingRun a b s j t i c) (hj : j < N)
    (hu : up ≤ N - i) (hd : down ≤ c + 1) :
    up + down + c ≤ phaseBudget N i := by
  have hc := actual_crossing_bound h hj
  have hij := crossing_run_count h
  exact phase_block_bound (by omega) hu hc hd

end CompressedDCT
