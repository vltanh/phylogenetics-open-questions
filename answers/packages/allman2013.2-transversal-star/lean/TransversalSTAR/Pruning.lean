module

public import TransversalSTAR.Finite

@[expose] public section
namespace TransversalSTAR

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem leaves_nonempty (T : Tree α) : T.leaves.Nonempty := by
  induction T with
  | leaf a => exact ⟨a, Finset.mem_singleton_self a⟩
  | fork l r ihl _ =>
      obtain ⟨a, ha⟩ := ihl
      exact ⟨a, Finset.mem_union_left _ ha⟩

/-- Restriction deletes exactly the unselected leaves. -/
theorem retain_leaves (S : Finset α) (T : Tree α) :
    Tree.optionLeaves (T.retain S) = T.leaves ∩ S := by
  induction T with
  | leaf a =>
      by_cases ha : a ∈ S <;> simp [Tree.retain, Tree.optionLeaves, Tree.leaves, ha]
  | fork l r ihl ihr =>
      cases hl : l.retain S with
      | none =>
          cases hr : r.retain S with
          | none =>
              simp only [hl, hr, Tree.optionLeaves] at ihl ihr
              simp [Tree.retain, hl, hr, Tree.optionLeaves, Tree.leaves,
                Finset.union_inter_distrib_right, ← ihl, ← ihr]
          | some r' =>
              simp only [hl, hr, Tree.optionLeaves] at ihl ihr
              simp [Tree.retain, hl, hr, Tree.optionLeaves, Tree.leaves,
                Finset.union_inter_distrib_right, ← ihl, ← ihr]
      | some l' =>
          cases hr : r.retain S with
          | none =>
              simp only [hl, hr, Tree.optionLeaves] at ihl ihr
              simp [Tree.retain, hl, hr, Tree.optionLeaves, Tree.leaves,
                Finset.union_inter_distrib_right, ← ihl, ← ihr]
          | some r' =>
              simp only [hl, hr, Tree.optionLeaves] at ihl ihr
              simp [Tree.retain, hl, hr, Tree.optionLeaves, Tree.leaves,
                Finset.union_inter_distrib_right, ← ihl, ← ihr]

theorem retain_none_iff (S : Finset α) (T : Tree α) :
    T.retain S = none ↔ T.leaves ∩ S = ∅ := by
  have h := retain_leaves S T
  cases hr : T.retain S with
  | none => simpa [hr, Tree.optionLeaves] using h.symm
  | some R =>
      simp only [hr, Tree.optionLeaves] at h
      have hn : T.leaves ∩ S ≠ ∅ := by
        rw [← h]
        exact Finset.Nonempty.ne_empty (leaves_nonempty R)
      simp [hn]

section Selected

variable {σ : Type*} [Fintype σ]

theorem mem_selected (u : σ → α) (s : σ) : u s ∈ selected u := by
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩

theorem retain_none_iff_no_choice (T : Tree α) (u : σ → α) :
    T.retain (selected u) = none ↔ ¬∃ s, u s ∈ T.leaves := by
  rw [retain_none_iff]
  constructor
  · intro he ⟨s, hs⟩
    have hm : u s ∈ T.leaves ∩ selected u := Finset.mem_inter.mpr ⟨hs, mem_selected u s⟩
    simp [he] at hm
  · intro he
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨haT, haU⟩
    rcases Finset.mem_image.mp haU with ⟨s, _, hs⟩
    subst a
    exact he ⟨s, haT⟩

theorem retained_pair_membership (T R : Tree α) (u : σ → α)
    (hr : T.retain (selected u) = some R) (s : σ) :
    u s ∈ R.leaves ↔ u s ∈ T.leaves := by
  have h := retain_leaves (selected u) T
  rw [hr] at h
  simp only [Tree.optionLeaves] at h
  rw [h]
  simp [mem_selected u s]

private theorem mrcaDepth_zero (T : Tree α) (a b : α)
    (h : ¬(a ∈ T.leaves ∧ b ∈ T.leaves)) : T.mrcaDepth a b = 0 := by
  cases T with
  | leaf _ => rfl
  | fork l r =>
      have hl : ¬(a ∈ l.leaves ∧ b ∈ l.leaves) := by
        intro hp
        exact h ⟨Finset.mem_union_left _ hp.1, Finset.mem_union_left _ hp.2⟩
      have hr : ¬(a ∈ r.leaves ∧ b ∈ r.leaves) := by
        intro hp
        exact h ⟨Finset.mem_union_right _ hp.1, Finset.mem_union_right _ hp.2⟩
      simp [Tree.mrcaDepth, hl, hr]

/-- The operational recursion is exactly depth in the literal, unary-suppressed pruning. -/
theorem depth_after_literal_pruning (T : Tree α) (u : σ → α) (i j : σ) :
    Tree.optionDepth (u i) (u j) (T.retain (selected u)) = prunedDepth u i j T := by
  classical
  induction T with
  | leaf a =>
      by_cases ha : a ∈ selected u <;>
        simp [Tree.retain, Tree.optionDepth, Tree.mrcaDepth, prunedDepth, ha]
  | fork l r ihl ihr =>
      cases hl : l.retain (selected u) with
      | none =>
          have hnl := (retain_none_iff_no_choice l u).mp hl
          have hpl : ¬(u i ∈ l.leaves ∧ u j ∈ l.leaves) := fun hp => hnl ⟨i, hp.1⟩
          cases hr : r.retain (selected u) with
          | none =>
              have hnr := (retain_none_iff_no_choice r u).mp hr
              have hpr : ¬(u i ∈ r.leaves ∧ u j ∈ r.leaves) := fun hp => hnr ⟨i, hp.1⟩
              simp [Tree.retain, hl, hr, Tree.optionDepth, prunedDepth, hpl, hpr]
          | some R =>
              have hri := retained_pair_membership r R u hr i
              have hrj := retained_pair_membership r R u hr j
              simp only [hr, Tree.optionDepth] at ihr
              by_cases hp : u i ∈ r.leaves ∧ u j ∈ r.leaves
              · simpa [Tree.retain, hl, hr, Tree.optionDepth, prunedDepth, hpl, hp, hnl, ind]
                  using ihr
              · have hR : ¬(u i ∈ R.leaves ∧ u j ∈ R.leaves) := by
                  simpa only [hri, hrj] using hp
                simp [Tree.retain, hl, hr, Tree.optionDepth, prunedDepth, hpl, hp,
                  mrcaDepth_zero R (u i) (u j) hR]
      | some L =>
          have hli := retained_pair_membership l L u hl i
          have hlj := retained_pair_membership l L u hl j
          simp only [hl, Tree.optionDepth] at ihl
          cases hr : r.retain (selected u) with
          | none =>
              have hnr := (retain_none_iff_no_choice r u).mp hr
              have hpr : ¬(u i ∈ r.leaves ∧ u j ∈ r.leaves) := fun hp => hnr ⟨i, hp.1⟩
              by_cases hp : u i ∈ l.leaves ∧ u j ∈ l.leaves
              · simpa [Tree.retain, hl, hr, Tree.optionDepth, prunedDepth, hp, hnr, ind]
                  using ihl
              · have hL : ¬(u i ∈ L.leaves ∧ u j ∈ L.leaves) := by
                  simpa only [hli, hlj] using hp
                simp [Tree.retain, hl, hr, Tree.optionDepth, prunedDepth, hp, hpr,
                  mrcaDepth_zero L (u i) (u j) hL]
          | some R =>
              have hri := retained_pair_membership r R u hr i
              have hrj := retained_pair_membership r R u hr j
              have hol : ∃ s, u s ∈ l.leaves := by
                by_contra h
                have := (retain_none_iff_no_choice l u).mpr h
                simp [hl] at this
              have hor : ∃ s, u s ∈ r.leaves := by
                by_contra h
                have := (retain_none_iff_no_choice r u).mpr h
                simp [hr] at this
              simp only [hr, Tree.optionDepth] at ihr
              simp [Tree.retain, hl, hr, Tree.optionDepth, Tree.mrcaDepth, prunedDepth,
                hli, hlj, hri, hrj, ihl, ihr, hol, hor, ind]

end Selected

end TransversalSTAR
